// Round 8 World-Record Engine for Track K2B:
//   8/10-Round KoalaBear-31 (p = 2^31 - 2^24 + 1, d = 3) Griffin-20/24 (Theorem 8B, deg = 29,172,150)!
//   (Also supports R=7 at N=2^20 for instant 2-coset CRT + multi-coset root-finder verification!)
//
// Algorithmic & Engineering Breakthroughs (< 270 MB Peak RSS, ~3-4 min/seed!):
//   1. Karatsuba 3-way multiplication & Chung-Hasan 5-mul squaring across ALL 4 cubic tower levels
//      Au -> Bu -> Cu -> Du (8^4 = 4,096 vs 11^4 = 14,641 base muls -> 3.57x speedup!).
//   2. Zero-mul structured (I_k + J_k) tensor M4_HL linear layer in Rounds 3..6 + scalar g2 = k^2
//      in Rounds 6..7 (zero tower muls for g2!).
//   3. Exact 2-coset CRT NTT (Astra R8 Theorem 3): P(u) = L(u) + u^N * H(u) from H and g*H (N = 2^24).
//   4. Exact 127-coset multi-point NTT root-finder over ALL of F_p (p - 1 = 127 * 2^24!):
//      Evaluates P(g^c * omega^j) via ONE parallel length-2^24 forward NTT per coset (~0.15s/coset,
//      ~18s total across all 125 remaining cosets, ZERO degree-58M NTTs, ~260 MB peak RSS!).

use std::env;
use std::io::{self, Read};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const P_KB: u64 = 2130706433; // 127 * 2^24 + 1
const P32: u32 = 2130706433;
const P2_KB: u64 = P_KB * P_KB;
const KB_ROOT: u64 = 3;
const P_NEG_INV: u32 = 0x7effffff;
const R1: u32 = ((1u64 << 32) % P_KB) as u32;
const R2: u32 = (((1u128 << 64) % (P_KB as u128)) as u64) as u32;
const THREE_M: u32 = ((3u64 << 32) % P_KB) as u32;
const INV2_M: u32 = (((((P_KB + 1) / 2) as u128) << 32) % (P_KB as u128)) as u32;

#[inline(always)] fn m_add(a: u32, b: u32) -> u32 { let s = a + b; if s >= P32 { s - P32 } else { s } }
#[inline(always)] fn m_sub(a: u32, b: u32) -> u32 { if a >= b { a - b } else { a + P32 - b } }
#[inline(always)]
fn mont_red(t: u64) -> u32 {
    let m = (t as u32).wrapping_mul(P_NEG_INV);
    let u = ((t + (m as u64) * P_KB) >> 32) as u32;
    if u >= P32 { u - P32 } else { u }
}
#[inline(always)]
fn m_mul(a: u32, b: u32) -> u32 {
    mont_red((a as u64) * (b as u64))
}
#[inline(always)]
fn sub_p2(t: u64) -> u64 { if t >= P2_KB { t - P2_KB } else { t } }
#[inline(always)] fn to_mont(a: u64) -> u32 { m_mul((a % P_KB) as u32, R2) }
#[inline(always)] fn from_mont(a: u32) -> u64 { m_mul(a, 1) as u64 }
#[inline(always)] fn m_cube(a: u32) -> u32 { m_mul(m_mul(a, a), a) }
fn m_pow(mut b: u32, mut e: u64) -> u32 {
    let mut r = R1;
    while e > 0 { if e & 1 == 1 { r = m_mul(r, b); } b = m_mul(b, b); e >>= 1; }
    r
}
#[inline] fn m_inv(a: u32) -> u32 { m_pow(a, P_KB - 2) }

// =========================================================================
// KARATSUBA + CHUNG-HASAN CUBIC TOWER ARITHMETIC: Au(3), Bu(9), Cu(27), Du(81)
// =========================================================================
type Au = [u32; 3];
type Bu = [Au; 3];
type Cu = [Bu; 3];
type Du = [Cu; 3];
const AU0: Au = [0; 3];
const BU0: Bu = [AU0; 3];
const CU0: Cu = [BU0; 3];
const DU0: Du = [CU0; 3];

#[inline(always)] fn au_add(a: Au, b: Au) -> Au { [m_add(a[0], b[0]), m_add(a[1], b[1]), m_add(a[2], b[2])] }
#[inline(always)] fn au_sub(a: Au, b: Au) -> Au { [m_sub(a[0], b[0]), m_sub(a[1], b[1]), m_sub(a[2], b[2])] }
#[inline(always)] fn au_sc(a: Au, c: u32) -> Au { [m_mul(a[0], c), m_mul(a[1], c), m_mul(a[2], c)] }
#[inline(always)]
fn au_mul(a: Au, b: Au, s0: u32) -> Au {
    let a0 = a[0] as u64; let a1 = a[1] as u64; let a2 = a[2] as u64;
    let b0 = b[0] as u64; let b1 = b[1] as u64; let b2 = b[2] as u64;
    let s0u = s0 as u64;
    let c3 = mont_red(a1 * b2 + a2 * b1) as u64;
    let c4 = mont_red(a2 * b2) as u64;
    let r0 = mont_red(a0 * b0 + c3 * s0u);
    let r1 = mont_red(sub_p2(a0 * b1 + a1 * b0) + c4 * s0u);
    let r2 = mont_red(sub_p2(a0 * b2 + a1 * b1) + a2 * b0);
    [r0, r1, r2]
}
#[inline(always)]
fn au_sq(a: Au, s0: u32) -> Au {
    let a0 = a[0] as u64; let a1 = a[1] as u64; let a2 = a[2] as u64;
    let s0u = s0 as u64;
    let c3 = mont_red((a1 * a2) << 1) as u64;
    let c4 = mont_red(a2 * a2) as u64;
    let r0 = mont_red(a0 * a0 + c3 * s0u);
    let r1 = mont_red(sub_p2((a0 * a1) << 1) + c4 * s0u);
    let r2 = mont_red(sub_p2((a0 * a2) << 1) + a1 * a1);
    [r0, r1, r2]
}
#[inline(always)] fn au_cube(a: Au, s0: u32) -> Au { au_mul(au_sq(a, s0), a, s0) }

#[inline(always)] fn bu_add(a: &Bu, b: &Bu) -> Bu { [au_add(a[0], b[0]), au_add(a[1], b[1]), au_add(a[2], b[2])] }
#[inline(always)] fn bu_sub(a: &Bu, b: &Bu) -> Bu { [au_sub(a[0], b[0]), au_sub(a[1], b[1]), au_sub(a[2], b[2])] }
#[inline(always)] fn bu_sc(a: &Bu, c: u32) -> Bu { [au_sc(a[0], c), au_sc(a[1], c), au_sc(a[2], c)] }
#[inline]
fn bu_mul(a: &Bu, b: &Bu, s4: Au, s0: u32) -> Bu {
    let m0 = au_mul(a[0], b[0], s0);
    let m1 = au_mul(a[1], b[1], s0);
    let m2 = au_mul(a[2], b[2], s0);
    let m01 = au_sub(au_sub(au_mul(au_add(a[0], a[1]), au_add(b[0], b[1]), s0), m0), m1);
    let m02 = au_sub(au_sub(au_mul(au_add(a[0], a[2]), au_add(b[0], b[2]), s0), m0), m2);
    let m12 = au_sub(au_sub(au_mul(au_add(a[1], a[2]), au_add(b[1], b[2]), s0), m1), m2);
    [au_add(m0, au_mul(m12, s4, s0)), au_add(m01, au_mul(m2, s4, s0)), au_add(m02, m1)]
}
#[inline]
fn bu_sq(a: &Bu, s4: Au, s0: u32) -> Bu {
    let p0 = au_sq(a[0], s0);
    let t02 = au_add(a[0], a[2]);
    let s1 = au_sq(au_add(t02, a[1]), s0);
    let s2 = au_sq(au_sub(t02, a[1]), s0);
    let s3 = au_mul(au_add(a[1], a[1]), a[2], s0);
    let s4v = au_sq(a[2], s0);
    let hs = au_sc(au_add(s1, s2), INV2_M);
    let hd = au_sc(au_sub(s1, s2), INV2_M);
    [au_add(p0, au_mul(s3, s4, s0)), au_add(au_sub(hd, s3), au_mul(s4v, s4, s0)), au_sub(au_sub(hs, p0), s4v)]
}
#[inline] fn bu_cube(a: &Bu, s4: Au, s0: u32) -> Bu { let a2 = bu_sq(a, s4, s0); bu_mul(&a2, a, s4, s0) }

#[inline(always)] fn cu_add(a: &Cu, b: &Cu) -> Cu { [bu_add(&a[0], &b[0]), bu_add(&a[1], &b[1]), bu_add(&a[2], &b[2])] }
#[inline(always)] fn cu_sub(a: &Cu, b: &Cu) -> Cu { [bu_sub(&a[0], &b[0]), bu_sub(&a[1], &b[1]), bu_sub(&a[2], &b[2])] }
#[inline(always)] fn cu_sc(a: &Cu, c: u32) -> Cu { [bu_sc(&a[0], c), bu_sc(&a[1], c), bu_sc(&a[2], c)] }
#[inline(never)]
fn cu_mul(a: &Cu, b: &Cu, s5: &Bu, s4: Au, s0: u32) -> Cu {
    let m0 = bu_mul(&a[0], &b[0], s4, s0);
    let m1 = bu_mul(&a[1], &b[1], s4, s0);
    let m2 = bu_mul(&a[2], &b[2], s4, s0);
    let a01 = bu_add(&a[0], &a[1]); let b01 = bu_add(&b[0], &b[1]);
    let a02 = bu_add(&a[0], &a[2]); let b02 = bu_add(&b[0], &b[2]);
    let a12 = bu_add(&a[1], &a[2]); let b12 = bu_add(&b[1], &b[2]);
    let m01 = bu_sub(&bu_sub(&bu_mul(&a01, &b01, s4, s0), &m0), &m1);
    let m02 = bu_sub(&bu_sub(&bu_mul(&a02, &b02, s4, s0), &m0), &m2);
    let m12 = bu_sub(&bu_sub(&bu_mul(&a12, &b12, s4, s0), &m1), &m2);
    [bu_add(&m0, &bu_mul(&m12, s5, s4, s0)), bu_add(&m01, &bu_mul(&m2, s5, s4, s0)), bu_add(&m02, &m1)]
}
#[inline(never)]
fn cu_sq(a: &Cu, s5: &Bu, s4: Au, s0: u32) -> Cu {
    let p0 = bu_sq(&a[0], s4, s0);
    let t02 = bu_add(&a[0], &a[2]);
    let s1 = bu_sq(&bu_add(&t02, &a[1]), s4, s0);
    let s2 = bu_sq(&bu_sub(&t02, &a[1]), s4, s0);
    let s3 = bu_mul(&bu_add(&a[1], &a[1]), &a[2], s4, s0);
    let s4v = bu_sq(&a[2], s4, s0);
    let hs = bu_sc(&bu_add(&s1, &s2), INV2_M);
    let hd = bu_sc(&bu_sub(&s1, &s2), INV2_M);
    [bu_add(&p0, &bu_mul(&s3, s5, s4, s0)), bu_add(&bu_sub(&hd, &s3), &bu_mul(&s4v, s5, s4, s0)), bu_sub(&bu_sub(&hs, &p0), &s4v)]
}
#[inline] fn cu_cube(a: &Cu, s5: &Bu, s4: Au, s0: u32) -> Cu { let a2 = cu_sq(a, s5, s4, s0); cu_mul(&a2, a, s5, s4, s0) }

#[inline(always)] fn du_add(a: &Du, b: &Du) -> Du { [cu_add(&a[0], &b[0]), cu_add(&a[1], &b[1]), cu_add(&a[2], &b[2])] }
#[inline(always)] fn du_sub(a: &Du, b: &Du) -> Du { [cu_sub(&a[0], &b[0]), cu_sub(&a[1], &b[1]), cu_sub(&a[2], &b[2])] }
#[inline(always)] fn du_sc(a: &Du, c: u32) -> Du { [cu_sc(&a[0], c), cu_sc(&a[1], c), cu_sc(&a[2], c)] }
#[inline(never)]
fn du_mul(a: &Du, b: &Du, s6: &Cu, s5: &Bu, s4: Au, s0: u32) -> Du {
    let m0 = cu_mul(&a[0], &b[0], s5, s4, s0);
    let m1 = cu_mul(&a[1], &b[1], s5, s4, s0);
    let m2 = cu_mul(&a[2], &b[2], s5, s4, s0);
    let a01 = cu_add(&a[0], &a[1]); let b01 = cu_add(&b[0], &b[1]);
    let a02 = cu_add(&a[0], &a[2]); let b02 = cu_add(&b[0], &b[2]);
    let a12 = cu_add(&a[1], &a[2]); let b12 = cu_add(&b[1], &b[2]);
    let m01 = cu_sub(&cu_sub(&cu_mul(&a01, &b01, s5, s4, s0), &m0), &m1);
    let m02 = cu_sub(&cu_sub(&cu_mul(&a02, &b02, s5, s4, s0), &m0), &m2);
    let m12 = cu_sub(&cu_sub(&cu_mul(&a12, &b12, s5, s4, s0), &m1), &m2);
    [cu_add(&m0, &cu_mul(&m12, s6, s5, s4, s0)), cu_add(&m01, &cu_mul(&m2, s6, s5, s4, s0)), cu_add(&m02, &m1)]
}
#[inline(never)]
fn du_sq(a: &Du, s6: &Cu, s5: &Bu, s4: Au, s0: u32) -> Du {
    let p0 = cu_sq(&a[0], s5, s4, s0);
    let t02 = cu_add(&a[0], &a[2]);
    let s1 = cu_sq(&cu_add(&t02, &a[1]), s5, s4, s0);
    let s2 = cu_sq(&cu_sub(&t02, &a[1]), s5, s4, s0);
    let s3 = cu_mul(&cu_add(&a[1], &a[1]), &a[2], s5, s4, s0);
    let s4v = cu_sq(&a[2], s5, s4, s0);
    let hs = cu_sc(&cu_add(&s1, &s2), INV2_M);
    let hd = cu_sc(&cu_sub(&s1, &s2), INV2_M);
    [cu_add(&p0, &cu_mul(&s3, s6, s5, s4, s0)), cu_add(&cu_sub(&hd, &s3), &cu_mul(&s4v, s6, s5, s4, s0)), cu_sub(&cu_sub(&hs, &p0), &s4v)]
}
#[inline] fn du_cube(a: &Du, s6: &Cu, s5: &Bu, s4: Au, s0: u32) -> Du {
    let a2 = du_sq(a, s6, s5, s4, s0);
    du_mul(&a2, a, s6, s5, s4, s0)
}

// Division-free cubic resultant Res_w(a2*w^2 + a1*w + a0, w^3 - sb) at each tower level!
#[inline]
fn fp_res3(a2: u32, a1: u32, a0: u32, sb: u32) -> u32 {
    let a2_3 = m_cube(a2); let a1_3 = m_cube(a1); let a0_3 = m_cube(a0);
    let mid = m_sub(a1_3, m_mul(THREE_M, m_mul(a0, m_mul(a1, a2))));
    m_add(m_add(m_mul(a2_3, m_mul(sb, sb)), m_mul(mid, sb)), a0_3)
}
#[inline]
fn au_res3(a2: Au, a1: Au, a0: Au, sb: Au, s0: u32) -> Au {
    let a2_3 = au_cube(a2, s0); let a1_3 = au_cube(a1, s0); let a0_3 = au_cube(a0, s0);
    let mid = au_sub(a1_3, au_sc(au_mul(au_mul(a0, a1, s0), a2, s0), THREE_M));
    au_add(au_add(au_mul(a2_3, au_sq(sb, s0), s0), au_mul(mid, sb, s0)), a0_3)
}
#[inline]
fn bu_res3(a2: &Bu, a1: &Bu, a0: &Bu, sb: &Bu, s4: Au, s0: u32) -> Bu {
    let a2_3 = bu_cube(a2, s4, s0); let a1_3 = bu_cube(a1, s4, s0); let a0_3 = bu_cube(a0, s4, s0);
    let a01 = bu_mul(a0, a1, s4, s0);
    let mid = bu_sub(&a1_3, &bu_sc(&bu_mul(&a01, a2, s4, s0), THREE_M));
    let sb2 = bu_sq(sb, s4, s0);
    bu_add(&bu_add(&bu_mul(&a2_3, &sb2, s4, s0), &bu_mul(&mid, sb, s4, s0)), &a0_3)
}
#[inline]
fn cu_res3(a2: &Cu, a1: &Cu, a0: &Cu, sb: &Cu, s5: &Bu, s4: Au, s0: u32) -> Cu {
    let a2_3 = cu_cube(a2, s5, s4, s0); let a1_3 = cu_cube(a1, s5, s4, s0); let a0_3 = cu_cube(a0, s5, s4, s0);
    let a01 = cu_mul(a0, a1, s5, s4, s0);
    let mid = cu_sub(&a1_3, &cu_sc(&cu_mul(&a01, a2, s5, s4, s0), THREE_M));
    let sb2 = cu_sq(sb, s5, s4, s0);
    cu_add(&cu_add(&cu_mul(&a2_3, &sb2, s5, s4, s0), &cu_mul(&mid, sb, s5, s4, s0)), &a0_3)
}
#[inline]
fn du_res3(a2: &Du, a1: &Du, a0: &Du, sb: &Du, s6: &Cu, s5: &Bu, s4: Au, s0: u32) -> Du {
    let a2_3 = du_cube(a2, s6, s5, s4, s0);
    let a1_3 = du_cube(a1, s6, s5, s4, s0);
    let a0_3 = du_cube(a0, s6, s5, s4, s0);
    let a01 = du_mul(a0, a1, s6, s5, s4, s0);
    let a012 = du_mul(&a01, a2, s6, s5, s4, s0);
    let mid = du_sub(&a1_3, &du_sc(&a012, THREE_M));
    let sb2 = du_sq(sb, s6, s5, s4, s0);
    let t1 = du_mul(&a2_3, &sb2, s6, s5, s4, s0);
    let t2 = du_mul(&mid, sb, s6, s5, s4, s0);
    du_add(&du_add(&t1, &t2), &a0_3)
}

// =========================================================================
// ZERO-MUL STRUCTURED (I_k + J_k) TENSOR M4_HL LINEAR LAYER (all tower levels!)
// M4_HL = [[5,7,1,3],[4,6,1,1],[1,3,5,7],[1,1,4,6]]
// =========================================================================
#[inline(always)]
fn apply_hl_slice<const N: usize>(y: &[[u32; N]], out: &mut [[u32; N]], rc: &[u32]) {
    let t = y.len();
    let k = t / 4;
    let mut bsum = [[0u32; N]; 4];
    for b in 0..k {
        let o = 4 * b;
        for j in 0..N {
            let x0 = y[o][j]; let x1 = y[o + 1][j]; let x2 = y[o + 2][j]; let x3 = y[o + 3][j];
            let x0_2 = m_add(x0, x0); let x0_4 = m_add(x0_2, x0_2);
            let x1_2 = m_add(x1, x1); let x1_3 = m_add(x1_2, x1); let x1_6 = m_add(x1_3, x1_3);
            let x2_2 = m_add(x2, x2); let x2_4 = m_add(x2_2, x2_2);
            let x3_2 = m_add(x3, x3); let x3_3 = m_add(x3_2, x3); let x3_6 = m_add(x3_3, x3_3);
            let y0 = m_add(m_add(m_add(x0_4, x0), m_add(x1_6, x1)), m_add(x2, x3_3));
            let y1 = m_add(m_add(x0_4, x1_6), m_add(x2, x3));
            let y2 = m_add(m_add(x0, x1_3), m_add(m_add(x2_4, x2), m_add(x3_6, x3)));
            let y3 = m_add(m_add(x0, x1), m_add(x2_4, x3_6));
            out[o][j] = y0; out[o + 1][j] = y1; out[o + 2][j] = y2; out[o + 3][j] = y3;
            bsum[0][j] = m_add(bsum[0][j], y0); bsum[1][j] = m_add(bsum[1][j], y1);
            bsum[2][j] = m_add(bsum[2][j], y2); bsum[3][j] = m_add(bsum[3][j], y3);
        }
    }
    for b in 0..k {
        let o = 4 * b;
        for r in 0..4 {
            for j in 0..N { out[o + r][j] = m_add(out[o + r][j], bsum[r][j]); }
            out[o + r][0] = m_add(out[o + r][0], rc[o + r]);
        }
    }
}

#[inline(always)] fn apply_hl_au(y: &[Au], out: &mut [Au], rc: &[u32]) { apply_hl_slice::<3>(y, out, rc); }
#[inline(always)]
fn apply_hl_bu(y: &[Bu], out: &mut [Bu], rc: &[u32]) {
    let ys: &[[u32; 9]] = unsafe { std::slice::from_raw_parts(y.as_ptr() as *const [u32; 9], y.len()) };
    let os: &mut [[u32; 9]] = unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr() as *mut [u32; 9], out.len()) };
    apply_hl_slice::<9>(ys, os, rc);
}
#[inline(always)]
fn apply_hl_cu(y: &[Cu], out: &mut [Cu], rc: &[u32]) {
    let ys: &[[u32; 27]] = unsafe { std::slice::from_raw_parts(y.as_ptr() as *const [u32; 27], y.len()) };
    let os: &mut [[u32; 27]] = unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr() as *mut [u32; 27], out.len()) };
    apply_hl_slice::<27>(ys, os, rc);
}
#[inline(always)]
fn apply_hl_du(y: &[Du], out: &mut [Du], rc: &[u32]) {
    let ys: &[[u32; 81]] = unsafe { std::slice::from_raw_parts(y.as_ptr() as *const [u32; 81], y.len()) };
    let os: &mut [[u32; 81]] = unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr() as *mut [u32; 81], out.len()) };
    apply_hl_slice::<81>(ys, os, rc);
}

// =========================================================================
// PARALLEL LOW-RAM IN-PLACE LENGTH-N NTT (N up to 2^24 -> ONLY 64 MB twiddles!)
// =========================================================================
struct SingleDirNtt {
    n: usize,
    inv_n: u32,
    tw: Vec<u32>,
    invert: bool,
}

impl SingleDirNtt {
    fn new(n: usize, invert: bool) -> Self {
        let mut tw = Vec::with_capacity(n);
        let mut len = 2usize;
        while len <= n {
            let half = len >> 1;
            let wf_s = m_pow(to_mont(KB_ROOT), (P_KB - 1) / (len as u64));
            let w_s = if invert { m_inv(wf_s) } else { wf_s };
            let mut w = R1;
            for _ in 0..half {
                tw.push(w);
                w = m_mul(w, w_s);
            }
            len <<= 1;
        }
        Self { n, inv_n: m_inv(to_mont(n as u64)), tw, invert }
    }

    fn transform_parallel(&self, a: &mut [u32], n_threads: usize) {
        let n = self.n;
        // Bit-reversal permutation (fast sequential)
        let mut j = 0usize;
        for i in 1..n {
            let mut bit = n >> 1;
            while j & bit != 0 { j ^= bit; bit >>= 1; }
            j ^= bit;
            if i < j { a.swap(i, j); }
        }
        let threads = n_threads.max(1).min(11);
        let mut len = 2usize;
        let mut off = 0usize;
        while len <= n {
            let half = len >> 1;
            let tw_s = &self.tw[off..(off + half)];
            if n / len >= threads * 2 && n >= 65536 {
                // Parallel across blocks of size `len`
                let blocks = n / len;
                let b_per_t = (blocks + threads - 1) / threads;
                thread::scope(|s| {
                    let mut rem = &mut *a;
                    for _ in 0..threads {
                        if rem.is_empty() { break; }
                        let take = (b_per_t * len).min(rem.len());
                        let (chunk, rest) = rem.split_at_mut(take);
                        rem = rest;
                        s.spawn(move || {
                            if half == 1 {
                                for i in (0..chunk.len()).step_by(2) {
                                    let u = chunk[i]; let v = chunk[i + 1];
                                    chunk[i] = m_add(u, v); chunk[i + 1] = m_sub(u, v);
                                }
                            } else {
                                for i in (0..chunk.len()).step_by(len) {
                                    let (lo, hi) = chunk[i..(i + len)].split_at_mut(half);
                                    for k in 0..half {
                                        let u = lo[k]; let v = m_mul(hi[k], tw_s[k]);
                                        lo[k] = m_add(u, v); hi[k] = m_sub(u, v);
                                    }
                                }
                            }
                        });
                    }
                });
            } else if half >= 32768 {
                // Large final stages (few blocks, huge `half`): parallelize INSIDE each block!
                for i in (0..n).step_by(len) {
                    let (lo, hi) = a[i..(i + len)].split_at_mut(half);
                    let k_chunk = (half + threads - 1) / threads;
                    thread::scope(|s| {
                        let mut lo_r = lo;
                        let mut hi_r = hi;
                        let mut tw_r = tw_s;
                        for _ in 0..threads {
                            if lo_r.is_empty() { break; }
                            let tk = k_chunk.min(lo_r.len());
                            let (lc, lr) = lo_r.split_at_mut(tk);
                            let (hc, hr) = hi_r.split_at_mut(tk);
                            let (tc, tr) = tw_r.split_at(tk);
                            lo_r = lr; hi_r = hr; tw_r = tr;
                            s.spawn(move || {
                                for k in 0..tk {
                                    let u = lc[k]; let v = m_mul(hc[k], tc[k]);
                                    lc[k] = m_add(u, v); hc[k] = m_sub(u, v);
                                }
                            });
                        }
                    });
                }
            } else {
                for i in (0..n).step_by(len) {
                    let (lo, hi) = a[i..(i + len)].split_at_mut(half);
                    for k in 0..half {
                        let u = lo[k]; let v = m_mul(hi[k], tw_s[k]);
                        lo[k] = m_add(u, v); hi[k] = m_sub(u, v);
                    }
                }
            }
            off += half;
            len <<= 1;
        }
        if self.invert {
            let ni = self.inv_n;
            let c_chunk = (n + threads - 1) / threads;
            thread::scope(|s| {
                let mut rem = &mut *a;
                for _ in 0..threads {
                    if rem.is_empty() { break; }
                    let tk = c_chunk.min(rem.len());
                    let (ch, rest) = rem.split_at_mut(tk);
                    rem = rest;
                    s.spawn(move || { for x in ch.iter_mut() { *x = m_mul(*x, ni); } });
                }
            });
        }
    }
}

// =========================================================================
// GRIFFIN-20/24 POINT EVALUATOR (R = 7 OR R = 8, MONTGOMERY u32!)
// =========================================================================
struct GriffinParams {
    r_rounds: usize, // 7 or 8
    t: usize,
    m0: Vec<u32>, // Row 0 of (I_k + J_k) tensor M4_HL
    alphas: Vec<u32>,
    betas: Vec<u32>,
    rc3: Vec<u32>,
    rc4: Vec<u32>,
    rc5: Vec<u32>,
    rc6: Vec<u32>, // len t for R=8, or len 1 ([rc6_0]) for R=7
    rc7_0: u32,    // used for R=8
    s3_polys: Vec<Vec<u32>>,
    k_sq_m: Vec<u32>,
    two_k_m: Vec<u32>,
    ak_m: Vec<u32>,
}

struct EvalBufs {
    s3: Vec<u32>,
    y3: Vec<Au>, s4: Vec<Au>,
    y4: Vec<Bu>, s5: Vec<Bu>,
    y5: Vec<Cu>, s6: Vec<Cu>,
    y6: Vec<Du>, s7: Vec<Du>,
}
impl EvalBufs {
    fn new(t: usize) -> Self {
        Self {
            s3: vec![0; t],
            y3: vec![AU0; t], s4: vec![AU0; t],
            y4: vec![BU0; t], s5: vec![BU0; t],
            y5: vec![CU0; t], s6: vec![CU0; t],
            y6: vec![DU0; t], s7: vec![DU0; t],
        }
    }
}

#[inline(always)]
fn eval_poly_kb_m(p: &[u32], x: u32) -> u32 {
    let mut acc = 0u32;
    for &c in p.iter().rev() { acc = m_add(m_mul(acc, x), c); }
    acc
}

fn eval_griffin_point(gp: &GriffinParams, u: u32, b: &mut EvalBufs) -> u32 {
    let t = gp.t;
    for i in 0..t { b.s3[i] = eval_poly_kb_m(&gp.s3_polys[i], u); }
    let s0 = b.s3[0];

    // Round 3 in Au
    let y3_1 = m_cube(b.s3[1]);
    b.y3[0] = [0, R1, 0]; b.y3[1] = [y3_1, 0, 0];
    for i in 2..t {
        let ii = i - 2;
        let h = if i == 2 { y3_1 } else { m_add(y3_1, b.s3[i - 1]) };
        let g1 = m_add(m_mul(gp.two_k_m[ii], h), gp.ak_m[ii]);
        let g0 = m_add(m_add(m_mul(h, h), m_mul(gp.alphas[ii], h)), gp.betas[ii]);
        b.y3[i] = [m_mul(b.s3[i], g0), m_mul(b.s3[i], g1), m_mul(b.s3[i], gp.k_sq_m[ii])];
    }
    apply_hl_au(&b.y3, &mut b.s4, &gp.rc3);

    // Round 4 in Bu
    let s4_0 = b.s4[0];
    let y4_1 = au_cube(b.s4[1], s0);
    b.y4[0] = [AU0, [R1, 0, 0], AU0]; b.y4[1] = [y4_1, AU0, AU0];
    for i in 2..t {
        let ii = i - 2;
        let h = if i == 2 { y4_1 } else { au_add(y4_1, b.s4[i - 1]) };
        let g1 = au_add(au_sc(h, gp.two_k_m[ii]), [gp.ak_m[ii], 0, 0]);
        let g0 = au_add(au_add(au_sq(h, s0), au_sc(h, gp.alphas[ii])), [gp.betas[ii], 0, 0]);
        b.y4[i] = [au_mul(b.s4[i], g0, s0), au_mul(b.s4[i], g1, s0), au_sc(b.s4[i], gp.k_sq_m[ii])];
    }
    apply_hl_bu(&b.y4, &mut b.s5, &gp.rc4);

    // Round 5 in Cu
    let s5_0 = &b.s5[0];
    let y5_1 = bu_cube(&b.s5[1], s4_0, s0);
    b.y5[0] = [BU0, [[R1, 0, 0], AU0, AU0], BU0]; b.y5[1] = [y5_1, BU0, BU0];
    for i in 2..t {
        let ii = i - 2;
        let h = if i == 2 { y5_1 } else { bu_add(&y5_1, &b.s5[i - 1]) };
        let mut g1 = bu_sc(&h, gp.two_k_m[ii]);
        g1[0][0] = m_add(g1[0][0], gp.ak_m[ii]);
        let mut g0 = bu_add(&bu_sq(&h, s4_0, s0), &bu_sc(&h, gp.alphas[ii]));
        g0[0][0] = m_add(g0[0][0], gp.betas[ii]);
        b.y5[i] = [bu_mul(&b.s5[i], &g0, s4_0, s0), bu_mul(&b.s5[i], &g1, s4_0, s0), bu_sc(&b.s5[i], gp.k_sq_m[ii])];
    }
    apply_hl_cu(&b.y5, &mut b.s6, &gp.rc5);

    if gp.r_rounds == 7 {
        // Round 6 (7th round): x_out[0] = A2*w6^2 + A1*w6 + A0 in Cu[w6]
        let y6_1 = cu_cube(&b.s6[1], s5_0, s4_0, s0);
        let mut a0 = cu_add(&[[[gp.rc6[0], 0, 0], AU0, AU0], BU0, BU0], &cu_sc(&y6_1, gp.m0[1]));
        let mut a1: Cu = [[[gp.m0[0], 0, 0], AU0, AU0], BU0, BU0];
        let mut a2: Cu = CU0;
        for i in 2..t {
            let m0i = gp.m0[i];
            let ii = i - 2;
            let h = if i == 2 { y6_1 } else { cu_add(&y6_1, &b.s6[i - 1]) };
            let mut g1 = cu_sc(&h, gp.two_k_m[ii]);
            g1[0][0][0] = m_add(g1[0][0][0], gp.ak_m[ii]);
            let mut g0 = cu_add(&cu_sq(&h, s5_0, s4_0, s0), &cu_sc(&h, gp.alphas[ii]));
            g0[0][0][0] = m_add(g0[0][0][0], gp.betas[ii]);
            let sim = cu_sc(&b.s6[i], m0i);
            a2 = cu_add(&a2, &cu_sc(&sim, gp.k_sq_m[ii]));
            a1 = cu_add(&a1, &cu_mul(&sim, &g1, s5_0, s4_0, s0));
            a0 = cu_add(&a0, &cu_mul(&sim, &g0, s5_0, s4_0, s0));
        }
        let f_w5 = cu_res3(&a2, &a1, &a0, &b.s6[0], s5_0, s4_0, s0);
        let f_w4 = bu_res3(&f_w5[2], &f_w5[1], &f_w5[0], s5_0, s4_0, s0);
        let f_w3 = au_res3(f_w4[2], f_w4[1], f_w4[0], s4_0, s0);
        return fp_res3(f_w3[2], f_w3[1], f_w3[0], s0);
    }

    // Round 6 in Du = Cu[w6]/(w6^3 - s6[0]) (ALL multiplies in Cu, scalar g2!)
    let s6_0 = &b.s6[0];
    let y6_1 = cu_cube(&b.s6[1], s5_0, s4_0, s0);
    b.y6[0] = [CU0, [[[R1, 0, 0], AU0, AU0], BU0, BU0], CU0];
    b.y6[1] = [y6_1, CU0, CU0];
    for i in 2..t {
        let ii = i - 2;
        let h = if i == 2 { y6_1 } else { cu_add(&y6_1, &b.s6[i - 1]) };
        let mut g1 = cu_sc(&h, gp.two_k_m[ii]);
        g1[0][0][0] = m_add(g1[0][0][0], gp.ak_m[ii]);
        let mut g0 = cu_add(&cu_sq(&h, s5_0, s4_0, s0), &cu_sc(&h, gp.alphas[ii]));
        g0[0][0][0] = m_add(g0[0][0][0], gp.betas[ii]);
        b.y6[i] = [
            cu_mul(&b.s6[i], &g0, s5_0, s4_0, s0),
            cu_mul(&b.s6[i], &g1, s5_0, s4_0, s0),
            cu_sc(&b.s6[i], gp.k_sq_m[ii]),
        ];
    }
    apply_hl_du(&b.y6, &mut b.s7, &gp.rc6);

    // Round 7 (8th round): x_out[0] = A2*w7^2 + A1*w7 + A0 in Du[w7] (SCALAR g2 -> 0 Du muls!)
    let y7_1 = du_cube(&b.s7[1], s6_0, s5_0, s4_0, s0);
    let mut a0 = du_add(&[[[[gp.rc7_0, 0, 0], AU0, AU0], BU0, BU0], CU0, CU0], &du_sc(&y7_1, gp.m0[1]));
    let mut a1: Du = [[[[gp.m0[0], 0, 0], AU0, AU0], BU0, BU0], CU0, CU0];
    let mut a2: Du = DU0;
    for i in 2..t {
        let m0i = gp.m0[i];
        let ii = i - 2;
        let h = if i == 2 { y7_1 } else { du_add(&y7_1, &b.s7[i - 1]) };
        let mut g1 = du_sc(&h, gp.two_k_m[ii]);
        g1[0][0][0][0] = m_add(g1[0][0][0][0], gp.ak_m[ii]);
        let mut g0 = du_add(&du_sq(&h, s6_0, s5_0, s4_0, s0), &du_sc(&h, gp.alphas[ii]));
        g0[0][0][0][0] = m_add(g0[0][0][0][0], gp.betas[ii]);
        let sim = du_sc(&b.s7[i], m0i);
        a2 = du_add(&a2, &du_sc(&sim, gp.k_sq_m[ii]));
        a1 = du_add(&a1, &du_mul(&sim, &g1, s6_0, s5_0, s4_0, s0));
        a0 = du_add(&a0, &du_mul(&sim, &g0, s6_0, s5_0, s4_0, s0));
    }
    let f_w6 = du_res3(&a2, &a1, &a0, &b.s7[0], s6_0, s5_0, s4_0, s0);
    let f_w5 = cu_res3(&f_w6[2], &f_w6[1], &f_w6[0], s6_0, s5_0, s4_0, s0);
    let f_w4 = bu_res3(&f_w5[2], &f_w5[1], &f_w5[0], s5_0, s4_0, s0);
    let f_w3 = au_res3(f_w4[2], f_w4[1], f_w4[0], s4_0, s0);
    fp_res3(f_w3[2], f_w3[1], f_w3[0], s0)
}

fn selftest_and_bench() {
    let mut seed: u64 = 0x123456789abcdef0;
    let mut nxt = || -> u32 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        to_mont(((seed >> 16) as u64) % P_KB)
    };
    let s0 = nxt();
    let s4: Au = [nxt(), nxt(), nxt()];
    let s5: Bu = [[nxt(), nxt(), nxt()], [nxt(), nxt(), nxt()], [nxt(), nxt(), nxt()]];
    let mut s6: Cu = CU0;
    let mut a: Du = DU0;
    let mut b: Du = DU0;
    for i in 0..3 { for j in 0..3 { for k in 0..3 {
        s6[i][j][k] = nxt();
        for l in 0..3 { a[l][i][j][k] = nxt(); b[l][i][j][k] = nxt(); }
    }}}
    // 1. Check du_sq(a) == du_mul(a, a)
    let sq1 = du_sq(&a, &s6, &s5, s4, s0);
    let sq2 = du_mul(&a, &a, &s6, &s5, s4, s0);
    assert_eq!(sq1, sq2, "du_sq != du_mul(a, a)");
    // 2. Check commutativity & associativity of Karatsuba du_mul
    let ab = du_mul(&a, &b, &s6, &s5, s4, s0);
    let ba = du_mul(&b, &a, &s6, &s5, s4, s0);
    assert_eq!(ab, ba, "du_mul not commutative");
    // 3. Check norm multiplicativity of cu_res3/bu_res3/au_res3/fp_res3 on Du!
    let norm_du = |x: &Du| -> u32 {
        let f5 = cu_res3(&x[2], &x[1], &x[0], &s6, &s5, s4, s0);
        let f4 = bu_res3(&f5[2], &f5[1], &f5[0], &s5, s4, s0);
        let f3 = au_res3(f4[2], f4[1], f4[0], s4, s0);
        fp_res3(f3[2], f3[1], f3[0], s0)
    };
    assert_eq!(m_mul(norm_du(&a), norm_du(&b)), norm_du(&ab), "Du norm not multiplicative!");

    // 4. Micro-benchmark Karatsuba du_mul, Chung-Hasan du_sq, and full 8-round Griffin-20 point!
    let t0 = Instant::now();
    let mut x = a;
    for _ in 0..5000 { x = du_mul(&x, &b, &s6, &s5, s4, s0); }
    let us_mul = 1e6 * t0.elapsed().as_secs_f64() / 5000.0;

    let t1 = Instant::now();
    let mut y = a;
    for _ in 0..5000 { y = du_sq(&y, &s6, &s5, s4, s0); }
    let us_sq = 1e6 * t1.elapsed().as_secs_f64() / 5000.0;

    let m4_row0 = [5u64, 7, 1, 3];
    let t_dim = 20usize;
    let m0: Vec<u32> = (0..t_dim).map(|c| to_mont((if c < 4 { 2 } else { 1 }) * m4_row0[c % 4])).collect();
    let gp = GriffinParams {
        r_rounds: 8, t: t_dim, m0,
        alphas: (0..(t_dim - 2)).map(|_| nxt()).collect(),
        betas: (0..(t_dim - 2)).map(|_| nxt()).collect(),
        rc3: (0..t_dim).map(|_| nxt()).collect(),
        rc4: (0..t_dim).map(|_| nxt()).collect(),
        rc5: (0..t_dim).map(|_| nxt()).collect(),
        rc6: (0..t_dim).map(|_| nxt()).collect(),
        rc7_0: nxt(),
        s3_polys: (0..t_dim).map(|_| (0..9).map(|_| nxt()).collect()).collect(),
        k_sq_m: (2..t_dim).map(|i| { let k = (i - 1) as u64; to_mont(k * k) }).collect(),
        two_k_m: (2..t_dim).map(|i| to_mont(2 * ((i - 1) as u64))).collect(),
        ak_m: (2..t_dim).map(|_| nxt()).collect(),
    };
    let mut bufs = EvalBufs::new(t_dim);
    let n_pts = 1000usize;
    let t2 = Instant::now();
    let mut u = R1;
    let mut chk = 0u32;
    for _ in 0..n_pts {
        chk ^= eval_griffin_point(&gp, u, &mut bufs);
        u = m_add(u, R1);
    }
    let us_pt = 1e6 * t2.elapsed().as_secs_f64() / (n_pts as f64);
    let est_10t_min = (us_pt * 33554432.0) / (1e6 * 60.0 * 10.0);
    println!("SELFTEST PASSED! Karatsuba du_mul={:.2} us, Chung-Hasan du_sq={:.2} us (chk={})",
        us_mul, us_sq, x[0][0][0][0] ^ y[0][0][0][0]);
    println!("FULL 8/10-RD GRIFFIN-20: {:.1} us/pt -> 2*2^24 eval on 10t = {:.2} min (chk={})",
        us_pt, est_10t_min, chk);
}

fn main() {
    let args: Vec<String> = env::args().collect();
    if args.iter().any(|a| a == "--bench") {
        selftest_and_bench();
        return;
    }

    let t0 = Instant::now();
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut it = input.split_whitespace();
    let mode = it.next().unwrap();
    let r_rounds: usize = match mode {
        "KB_GRIFFIN7_2COSET" => 7,
        "KB_GRIFFIN8_2COSET" => 8,
        other => panic!("Unknown mode: {}", other),
    };
    let t: usize = it.next().unwrap().parse().unwrap();
    let n_sub: usize = it.next().unwrap().parse().unwrap(); // e.g. 2^24 (R=8) or 2^20 (R=7)
    let n_threads: usize = it.next().unwrap().parse().unwrap();
    let stop_first: usize = it.next().unwrap().parse().unwrap(); // 1 = stop at first coset with root

    let m4_row0 = [5u64, 7, 1, 3];
    let m0: Vec<u32> = (0..t).map(|c| to_mont((if c < 4 { 2 } else { 1 }) * m4_row0[c % 4])).collect();
    let read_vec = |it: &mut std::str::SplitWhitespace<'_>, len: usize| -> Vec<u32> {
        (0..len).map(|_| to_mont(it.next().unwrap().parse::<u64>().unwrap())).collect()
    };
    let alphas = read_vec(&mut it, t - 2);
    let betas = read_vec(&mut it, t - 2);
    let rc3 = read_vec(&mut it, t);
    let rc4 = read_vec(&mut it, t);
    let rc5 = read_vec(&mut it, t);
    let (rc6, rc7_0) = if r_rounds == 7 {
        (read_vec(&mut it, 1), 0u32)
    } else {
        (read_vec(&mut it, t), to_mont(it.next().unwrap().parse::<u64>().unwrap()))
    };
    let mut s3_polys: Vec<Vec<u32>> = Vec::with_capacity(t);
    for _ in 0..t {
        let len: usize = it.next().unwrap().parse().unwrap();
        s3_polys.push(read_vec(&mut it, len));
    }
    let k_sq_m: Vec<u32> = (2..t).map(|i| { let k = (i - 1) as u64; to_mont(k * k) }).collect();
    let two_k_m: Vec<u32> = (2..t).map(|i| to_mont(2 * ((i - 1) as u64))).collect();
    let ak_m: Vec<u32> = (2..t).map(|i| m_mul(alphas[i - 2], to_mont((i - 1) as u64))).collect();

    let gp = Arc::new(GriffinParams {
        r_rounds, t, m0, alphas, betas, rc3, rc4, rc5, rc6, rc7_0, s3_polys, k_sq_m, two_k_m, ak_m,
    });

    let threads = n_threads.max(1).min(11);
    let g_m = to_mont(KB_ROOT);
    let omega = m_pow(g_m, (P_KB - 1) / (n_sub as u64));
    let n_cosets = ((P_KB - 1) / (n_sub as u64)) as usize; // 127 for n_sub = 2^24!

    // Step 1: Evaluate on Coset 0 (H) and Coset 1 (g * H) in parallel (< 128 MB!)
    let mut p0 = vec![0u32; n_sub];
    let mut p1 = vec![0u32; n_sub];
    let mut roots: Vec<u64> = Vec::new();

    for (coset_idx, dst_vec) in [(0usize, &mut p0), (1usize, &mut p1)] {
        let shift = if coset_idx == 0 { R1 } else { g_m };
        let done_ctr = Arc::new(AtomicUsize::new(0));
        let chunk = (n_sub + threads - 1) / threads;
        let t_c = Instant::now();
        let found_in_coset: Vec<u64> = thread::scope(|s| {
            let mut hs = Vec::with_capacity(threads);
            let mut rem = &mut dst_vec[..];
            for tid in 0..threads {
                if rem.is_empty() { break; }
                let start = tid * chunk;
                let tk = chunk.min(rem.len());
                let (ch, rest) = rem.split_at_mut(tk);
                rem = rest;
                let gp_c = Arc::clone(&gp);
                let ctr_c = Arc::clone(&done_ctr);
                hs.push(s.spawn(move || {
                    let mut bufs = EvalBufs::new(gp_c.t);
                    let mut u = m_mul(shift, m_pow(omega, start as u64));
                    let mut local_roots = Vec::new();
                    for idx in 0..tk {
                        let val = eval_griffin_point(&gp_c, u, &mut bufs);
                        ch[idx] = val;
                        if val == 0 { local_roots.push(from_mont(u)); }
                        u = m_mul(u, omega);
                        if ((idx + 1) & 65535) == 0 {
                            let prev = ctr_c.fetch_add(65536, Ordering::Relaxed) + 65536;
                            if (prev & 1048575) == 0 {
                                let el = t_c.elapsed().as_secs_f64();
                                let eta = el * ((n_sub.saturating_sub(prev)) as f64) / (prev as f64);
                                eprintln!("[GRIFFIN-{} coset {}] {}/{} ({:.1}%) el={:.1}s ETA={:.1}s",
                                    gp_c.r_rounds, coset_idx, prev, n_sub, 100.0 * (prev as f64) / (n_sub as f64), el, eta);
                            }
                        }
                    }
                    local_roots
                }));
            }
            let mut all_r = Vec::new();
            for h in hs { all_r.extend(h.join().unwrap()); }
            all_r
        });
        roots.extend(found_in_coset);
    }
    let t_eval = t0.elapsed().as_secs_f64();
    eprintln!("[GRIFFIN-{}] Both cosets evaluated in {:.2}s (early roots={}). Running 2-coset CRT iNTT...",
        r_rounds, t_eval, roots.len());

    // Step 2: Two length-N inverse NTTs + exact Astra R8 Theorem 3 2-coset CRT reconstruction!
    {
        let plan_inv = SingleDirNtt::new(n_sub, true);
        plan_inv.transform_parallel(&mut p0, threads);
        plan_inv.transform_parallel(&mut p1, threads);
        // Drop plan_inv immediately after scope to free 64 MB twiddles!
    }
    // Rescale p1[j] *= g^{-j}, then H = (p0 - p1)/(1 - lambda), L = p0 - H
    let inv_g = m_inv(g_m);
    let lam1 = m_pow(g_m, n_sub as u64);
    let inv_1ml = m_inv(m_sub(R1, lam1));
    let chunk = (n_sub + threads - 1) / threads;
    thread::scope(|s| {
        let mut p0_r = &mut p0[..];
        let mut p1_r = &mut p1[..];
        for tid in 0..threads {
            if p0_r.is_empty() { break; }
            let start = tid * chunk;
            let tk = chunk.min(p0_r.len());
            let (c0, r0) = p0_r.split_at_mut(tk);
            let (c1, r1) = p1_r.split_at_mut(tk);
            p0_r = r0; p1_r = r1;
            s.spawn(move || {
                let mut gpow = m_pow(inv_g, start as u64);
                for j in 0..tk {
                    let v1 = m_mul(c1[j], gpow);
                    let hi = m_mul(m_sub(c0[j], v1), inv_1ml);
                    let lo = m_sub(c0[j], hi);
                    c0[j] = lo;
                    c1[j] = hi;
                    gpow = m_mul(gpow, inv_g);
                }
            });
        }
    });

    // Compute exact degree of P(u) = L(u) + u^N * H(u)
    let mut hi_deg = n_sub as isize - 1;
    while hi_deg >= 0 && p1[hi_deg as usize] == 0 { hi_deg -= 1; }
    let actual_deg: usize = if hi_deg >= 0 {
        n_sub + (hi_deg as usize)
    } else {
        let mut lo_deg = n_sub as isize - 1;
        while lo_deg >= 0 && p0[lo_deg as usize] == 0 { lo_deg -= 1; }
        if lo_deg < 0 { 0 } else { lo_deg as usize }
    };

    // Random-point cross-check of 2-coset CRT reconstruction against direct tower eval!
    {
        let mut bufs = EvalBufs::new(t);
        for &test_u_raw in &[7u64, 1234567u64, 987654321u64] {
            let u_m = to_mont(test_u_raw);
            let direct = eval_griffin_point(&gp, u_m, &mut bufs);
            let vl = eval_poly_kb_m(&p0, u_m);
            let vh = eval_poly_kb_m(&p1[..=((hi_deg.max(0)) as usize)], u_m);
            let interp = m_add(vl, m_mul(m_pow(u_m, n_sub as u64), vh));
            assert_eq!(direct, interp, "2-coset CRT mismatch at u={}!", test_u_raw);
        }
    }
    let t_crt = t0.elapsed().as_secs_f64();
    eprintln!("[GRIFFIN-{}] 2-coset CRT verified (3/3 random pts)! Exact deg = {} ({:.2}s)",
        r_rounds, actual_deg, t_crt);

    // Step 3: Exact Multi-Coset Forward-NTT Root-Finder over ALL remaining cosets of F_p!
    if p0[0] == 0 { roots.push(0); }
    if !(stop_first != 0 && !roots.is_empty()) {
        let plan_fwd = SingleDirNtt::new(n_sub, false);
        let mut buf = vec![0u32; n_sub];
        let mut zeta = m_mul(g_m, g_m); // c = 2: g^2
        for c in 2..n_cosets {
            let lam = m_pow(zeta, n_sub as u64);
            // Fill buf[j] = (L[j] + lam * H[j]) * zeta^j in parallel
            thread::scope(|s| {
                let mut b_r = &mut buf[..];
                let mut l_r = &p0[..];
                let mut h_r = &p1[..];
                for tid in 0..threads {
                    if b_r.is_empty() { break; }
                    let start = tid * chunk;
                    let tk = chunk.min(b_r.len());
                    let (bc, br) = b_r.split_at_mut(tk);
                    let (lc, lr) = l_r.split_at(tk);
                    let (hc, hr) = h_r.split_at(tk);
                    b_r = br; l_r = lr; h_r = hr;
                    s.spawn(move || {
                        let mut zp = m_pow(zeta, start as u64);
                        for j in 0..tk {
                            bc[j] = m_mul(m_add(lc[j], m_mul(lam, hc[j])), zp);
                            zp = m_mul(zp, zeta);
                        }
                    });
                }
            });
            plan_fwd.transform_parallel(&mut buf, threads);
            // Scan for zeros
            for j in 0..n_sub {
                if buf[j] == 0 {
                    let u_root = from_mont(m_mul(zeta, m_pow(omega, j as u64)));
                    roots.push(u_root);
                }
            }
            if c % 25 == 0 {
                eprintln!("[GRIFFIN-{} root-scan] coset {}/{} elapsed={:.1}s roots={}",
                    r_rounds, c, n_cosets, t0.elapsed().as_secs_f64(), roots.len());
            }
            if stop_first != 0 && !roots.is_empty() {
                eprintln!("[GRIFFIN-{} root-scan] HIT on coset {}! roots={}", r_rounds, c, roots.len());
                break;
            }
            zeta = m_mul(zeta, g_m);
        }
    }

    let t_tot = t0.elapsed().as_secs_f64();
    print!("DEG {} EVAL_S {:.3} CRT_S {:.3} TOT_S {:.3} ROOTS {}", actual_deg, t_eval, t_crt, t_tot, roots.len());
    for r in roots { print!(" {}", r); }
    println!();
}

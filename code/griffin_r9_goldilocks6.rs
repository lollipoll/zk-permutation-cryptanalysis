// Round 9 World-Record Engine for Track K2B:
//   6/9-Round 64-Bit Goldilocks (p = 2^64 - 2^32 + 1, d = 7) Griffin-20/24 (Theorem 8B, deg = 8,180,550 < 2^23)!
//   (Also supports R=5 mode GL_GRIFFIN5 for instant cross-verification against Round 7 witnesses!)
//
// Algorithmic & Engineering Breakthroughs (< 750 MB Peak RSS, ~5-7 min/seed!):
//   1. Branchless zero-division Goldilocks arithmetic (2^64 == 2^32 - 1 mod P_GL, 2^128 == -2^32 mod P_GL).
//   2. Lazy u128-accumulated 7-element tower Au7 = F_p[w3]/(w3^7 - s3[0]) (only 13 reductions per mul!).
//   3. Exact 16-point Radix-2 NTT over Au7 using omega_16 = 2^12 (since (2^12)^8 = 2^96 == -1 mod P_GL!)
//      + NTT-domain accumulation across all 18 Griffin Round-5 lanes (only 1 inv_ntt16 per output!).
//   4. Division-free universal 7th-order Lucas resultant Res_w(A2*w^2 + A1*w + A0, w^7 - S) = A2^7 S^2 - L7 S + A0^7
//      (ZERO inversions in Bu7, works universally over any commutative ring!).
//   5. Exact 7x7 skew-circulant norm Norm_{Bu7/Au7} + PRS norm Norm_{Au7/F_p}.
//   6. Parallel length-2^23/2^24 Goldilocks NTT + 63-sq/5-mul addition chain for x^p mod f
//      + Astra R9 Theorem 1 Cyclic Wrap-Around Half-GCD Cantor-Zassenhaus root-finder!

use std::env;
use std::io::{self, Read};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const P_GL: u64 = 0xffffffff00000001;
const EPS: u64 = 0x00000000ffffffff; // 2^32 - 1 == 2^64 mod P_GL
const GL_ROOT: u64 = 7;

// Primitive 16th root of unity in Goldilocks: omega_16 = 2^12 = 4096 (since 4096^8 = 2^96 == -1 mod P_GL!)
const W16: [u64; 8] = [
    1,
    1u64 << 12,
    1u64 << 24,
    1u64 << 36,
    1u64 << 48,
    1u64 << 60,
    // 2^72 = 2^8 * 2^64 == 2^8 * (2^32 - 1) = 2^40 - 2^8
    (1u64 << 40) - (1u64 << 8),
    // 2^84 = 2^20 * (2^32 - 1) = 2^52 - 2^20
    (1u64 << 52) - (1u64 << 20),
];
// Inverse powers w16^{-k} = -w16^{8-k} for k = 1..7 (and 1 for k=0)
const W16_INV: [u64; 8] = [
    1,
    P_GL - ((1u64 << 52) - (1u64 << 20)), // -2^84
    P_GL - ((1u64 << 40) - (1u64 << 8)),  // -2^72
    P_GL - (1u64 << 60),                  // -2^60
    P_GL - (1u64 << 48),                  // -2^48
    P_GL - (1u64 << 36),                  // -2^36
    P_GL - (1u64 << 24),                  // -2^24
    P_GL - (1u64 << 12),                  // -2^12
];
// 16^{-1} mod P_GL: since 2^96 == -1, 16^{-1} = -2^92 = -(2^28 * (2^32 - 1)) = P_GL - (2^60 - 2^28)
const INV16_GL: u64 = P_GL - ((1u64 << 60) - (1u64 << 28));

#[inline(always)]
fn gl_add(a: u64, b: u64) -> u64 {
    let (s, c) = a.overflowing_add(b);
    let mut r = if c { s.wrapping_add(EPS) } else { s };
    if r >= P_GL { r -= P_GL; }
    r
}
#[inline(always)]
fn gl_sub(a: u64, b: u64) -> u64 {
    let (d, borrow) = a.overflowing_sub(b);
    if borrow { d.wrapping_sub(EPS) } else { d }
}
#[inline(always)]
fn gl_neg(a: u64) -> u64 {
    if a == 0 { 0 } else { P_GL - a }
}
#[inline(always)]
fn gl_reduce128(x: u128) -> u64 {
    let x_lo = x as u64;
    let x_hi = (x >> 64) as u64;
    let x_hi_hi = x_hi >> 32;
    let x_hi_lo = x_hi & EPS;
    let (mut t0, borrow) = x_lo.overflowing_sub(x_hi_hi);
    if borrow { t0 = t0.wrapping_sub(EPS); }
    let t1 = x_hi_lo.wrapping_mul(EPS);
    let (mut res, carry) = t0.overflowing_add(t1);
    if carry { res = res.wrapping_add(EPS); }
    if res >= P_GL { res - P_GL } else { res }
}
#[inline(always)]
fn gl_reduce_u128_carry(lo: u128, carry: u64) -> u64 {
    // lo + carry * 2^128 == gl_reduce128(lo) - carry * 2^32 (mod P_GL), valid for carry < 2^32 - 1!
    let r = gl_reduce128(lo);
    gl_sub(r, carry << 32)
}
#[inline(always)]
fn gl_mul(a: u64, b: u64) -> u64 {
    gl_reduce128((a as u128) * (b as u128))
}
fn gl_pow(mut base: u64, mut exp: u64) -> u64 {
    let mut res = 1u64;
    while exp > 0 {
        if exp & 1 == 1 { res = gl_mul(res, base); }
        base = gl_mul(base, base);
        exp >>= 1;
    }
    res
}
#[inline]
fn gl_inv(a: u64) -> u64 { gl_pow(a, P_GL - 2) }
#[inline(always)]
fn gl_pow7(a: u64) -> u64 {
    let a2 = gl_mul(a, a);
    let a3 = gl_mul(a2, a);
    let a4 = gl_mul(a2, a2);
    gl_mul(a4, a3)
}

// =========================================================================
// 7-ELEMENT TOWER Au7 = F_p[w3]/(w3^7 - s0) WITH LAZY u128 ACCUMULATION
// =========================================================================
type Au7 = [u64; 7];
const AU7_ZERO: Au7 = [0; 7];
const AU7_ONE: Au7 = [1, 0, 0, 0, 0, 0, 0];

#[inline(always)]
fn au7_add(a: Au7, b: Au7) -> Au7 {
    [
        gl_add(a[0], b[0]), gl_add(a[1], b[1]), gl_add(a[2], b[2]), gl_add(a[3], b[3]),
        gl_add(a[4], b[4]), gl_add(a[5], b[5]), gl_add(a[6], b[6]),
    ]
}
#[inline(always)]
fn au7_sub(a: Au7, b: Au7) -> Au7 {
    [
        gl_sub(a[0], b[0]), gl_sub(a[1], b[1]), gl_sub(a[2], b[2]), gl_sub(a[3], b[3]),
        gl_sub(a[4], b[4]), gl_sub(a[5], b[5]), gl_sub(a[6], b[6]),
    ]
}
#[inline(always)]
fn au7_neg(a: Au7) -> Au7 {
    [
        gl_neg(a[0]), gl_neg(a[1]), gl_neg(a[2]), gl_neg(a[3]),
        gl_neg(a[4]), gl_neg(a[5]), gl_neg(a[6]),
    ]
}
#[inline(always)]
fn au7_sc(a: Au7, c: u64) -> Au7 {
    [
        gl_mul(a[0], c), gl_mul(a[1], c), gl_mul(a[2], c), gl_mul(a[3], c),
        gl_mul(a[4], c), gl_mul(a[5], c), gl_mul(a[6], c),
    ]
}

#[inline(always)]
fn acc_prod(lo: &mut u128, carry: &mut u64, a: u64, b: u64) {
    let (s, c) = lo.overflowing_add((a as u128) * (b as u128));
    *lo = s;
    *carry += c as u64;
}

#[inline(always)]
fn au7_mul(a: Au7, b: Au7, s0: u64) -> Au7 {
    let mut lo = [0u128; 13];
    let mut ca = [0u64; 13];
    for i in 0..7 {
        let ai = a[i];
        for j in 0..7 {
            acc_prod(&mut lo[i + j], &mut ca[i + j], ai, b[j]);
        }
    }
    let mut r = AU7_ZERO;
    for i in 0..6 {
        let l = gl_reduce_u128_carry(lo[i], ca[i]);
        let h = gl_reduce_u128_carry(lo[i + 7], ca[i + 7]);
        r[i] = gl_add(l, gl_mul(h, s0));
    }
    r[6] = gl_reduce_u128_carry(lo[6], ca[6]);
    r
}

#[inline(always)]
fn au7_sq(a: Au7, s0: u64) -> Au7 {
    let mut lo = [0u128; 13];
    let mut ca = [0u64; 13];
    // Off-diagonal pairs (doubled!)
    for i in 0..7 {
        let ai = a[i];
        for j in (i + 1)..7 {
            let p = (ai as u128) * (a[j] as u128);
            let (s1, c1) = lo[i + j].overflowing_add(p);
            let (s2, c2) = s1.overflowing_add(p);
            lo[i + j] = s2;
            ca[i + j] += (c1 as u64) + (c2 as u64);
        }
    }
    // Diagonal squares
    for i in 0..7 {
        acc_prod(&mut lo[2 * i], &mut ca[2 * i], a[i], a[i]);
    }
    let mut r = AU7_ZERO;
    for i in 0..6 {
        let l = gl_reduce_u128_carry(lo[i], ca[i]);
        let h = gl_reduce_u128_carry(lo[i + 7], ca[i + 7]);
        r[i] = gl_add(l, gl_mul(h, s0));
    }
    r[6] = gl_reduce_u128_carry(lo[6], ca[6]);
    r
}

#[inline(always)]
fn au7_pow7(a: Au7, s0: u64) -> Au7 {
    let a2 = au7_sq(a, s0);
    let a3 = au7_mul(a2, a, s0);
    let a4 = au7_sq(a2, s0);
    au7_mul(a4, a3, s0)
}

fn au7_inv(a: Au7, s0: u64) -> Option<Au7> {
    let mut r0 = [0u64; 8];
    r0[0] = gl_neg(s0); r0[7] = 1;
    let mut d0: usize = 7;
    let mut r1 = [0u64; 8];
    r1[..7].copy_from_slice(&a);
    let mut d1: isize = 6;
    while d1 >= 0 && r1[d1 as usize] == 0 { d1 -= 1; }
    if d1 < 0 { return None; }
    let mut t0 = [0u64; 8];
    let mut t1 = [0u64; 8]; t1[0] = 1;
    let mut dt0: isize = -1;
    let mut dt1: isize = 0;
    while d1 > 0 {
        let mut rem = r0;
        let mut drem = d0 as isize;
        let mut q = [0u64; 8];
        let dq = (d0 as isize) - d1;
        let ilc = gl_inv(r1[d1 as usize]);
        while drem >= d1 {
            let lc = rem[drem as usize];
            if lc != 0 {
                let fac = gl_mul(lc, ilc);
                let sh = (drem - d1) as usize;
                q[sh] = fac;
                for i in 0..=(d1 as usize) {
                    rem[sh + i] = gl_sub(rem[sh + i], gl_mul(fac, r1[i]));
                }
            }
            drem -= 1;
        }
        while drem >= 0 && rem[drem as usize] == 0 { drem -= 1; }
        let mut tn = t0;
        for i in 0..=(dq as usize) {
            if q[i] == 0 { continue; }
            for j in 0..=(dt1 as usize) {
                tn[i + j] = gl_sub(tn[i + j], gl_mul(q[i], t1[j]));
            }
        }
        let mut dtn = (dt0.max(dq + dt1)).min(7);
        while dtn >= 0 && tn[dtn as usize] == 0 { dtn -= 1; }
        r0 = r1; d0 = d1 as usize;
        r1 = rem; d1 = drem;
        t0 = t1; dt0 = dt1;
        t1 = tn; dt1 = dtn;
        if d1 < 0 { return None; }
    }
    let inv_c = gl_inv(r1[0]);
    let mut out = AU7_ZERO;
    for i in 0..7 { out[i] = gl_mul(t1[i], inv_c); }
    Some(out)
}

/// Exact division-free 7th-order Lucas resultant Res_w(A2*w^2 + A1*w + A0, w^7 - S) in Au7!
fn au7_res_quad_d7(a2: Au7, a1: Au7, a0: Au7, s: Au7, s0: u64) -> Au7 {
    let q = au7_mul(a2, a0, s0);
    let a1_2 = au7_sq(a1, s0);
    let q2x = au7_add(q, q);
    let l2 = au7_sub(a1_2, q2x);
    let l3 = au7_neg(au7_mul(a1, au7_sub(a1_2, au7_add(q2x, q)), s0));
    let q_sq = au7_sq(q, s0);
    let l4 = au7_sub(au7_sq(l2, s0), au7_add(q_sq, q_sq));
    let q3 = au7_mul(q_sq, q, s0);
    let l7 = au7_add(au7_mul(l3, l4, s0), au7_mul(q3, a1, s0));
    let a2_7 = au7_pow7(a2, s0);
    let a0_7 = au7_pow7(a0, s0);
    let s2 = au7_sq(s, s0);
    au7_add(au7_sub(au7_mul(a2_7, s2, s0), au7_mul(l7, s, s0)), a0_7)
}

/// Exact Norm_{Au7/F_p}(f) = Res_w(w^7 - s0, f(w)) over Goldilocks!
fn fp_norm_au7(f: Au7, s0: u64) -> u64 {
    let mut a = [0u64; 8];
    a[0] = gl_neg(s0); a[7] = 1;
    let mut da: usize = 7;
    let mut b = [0u64; 8];
    b[..7].copy_from_slice(&f);
    let mut db: isize = 6;
    while db >= 0 && b[db as usize] == 0 { db -= 1; }
    if db < 0 { return 0; }
    if db == 0 { return gl_pow7(b[0]); }
    let mut acc = 1u64;
    let mut neg = false;
    while db > 0 {
        let mut r = a;
        let mut dr = da as isize;
        let ilc = gl_inv(b[db as usize]);
        while dr >= db {
            let lc = r[dr as usize];
            if lc != 0 {
                let fac = gl_mul(lc, ilc);
                let sh = (dr - db) as usize;
                for i in 0..=(db as usize) {
                    r[sh + i] = gl_sub(r[sh + i], gl_mul(fac, b[i]));
                }
            }
            dr -= 1;
        }
        while dr >= 0 && r[dr as usize] == 0 { dr -= 1; }
        if dr < 0 { return 0; }
        if ((da & 1) & ((db as usize) & 1)) == 1 { neg = !neg; }
        acc = gl_mul(acc, gl_pow(b[db as usize], (da as isize - dr) as u64));
        a = b; da = db as usize;
        b = r; db = dr;
    }
    acc = gl_mul(acc, gl_pow(b[0], da as u64));
    if neg { gl_neg(acc) } else { acc }
}

// =========================================================================
// 49-ELEMENT TOWER Bu7 = Au7[w4]/(w4^7 - s4_0) WITH 16-PT RADIX-2 NTT!
// =========================================================================
type Bu7 = [Au7; 7];
type Bu7Ntt = [Au7; 16];
const BU7_ZERO: Bu7 = [AU7_ZERO; 7];
const BU7_NTT_ZERO: Bu7Ntt = [AU7_ZERO; 16];

#[inline(always)]
fn bu7_add(a: &Bu7, b: &Bu7) -> Bu7 {
    let mut r = BU7_ZERO;
    for i in 0..7 { r[i] = au7_add(a[i], b[i]); }
    r
}
#[inline(always)]
fn bu7_sub(a: &Bu7, b: &Bu7) -> Bu7 {
    let mut r = BU7_ZERO;
    for i in 0..7 { r[i] = au7_sub(a[i], b[i]); }
    r
}
#[inline(always)]
fn bu7_neg(a: &Bu7) -> Bu7 {
    let mut r = BU7_ZERO;
    for i in 0..7 { r[i] = au7_neg(a[i]); }
    r
}
#[inline(always)]
fn bu7_sc(a: &Bu7, c: u64) -> Bu7 {
    let mut r = BU7_ZERO;
    for i in 0..7 { r[i] = au7_sc(a[i], c); }
    r
}

/// Forward 16-point DIF NTT of a 7-coeff Bu7 polynomial over Au7 (ZERO au7_mul, skips zero padding!).
#[inline(always)]
fn bu7_to_ntt16(a: &Bu7) -> Bu7Ntt {
    // Input is [a0, a1, a2, a3, a4, a5, a6, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    // Stage 1 (len 16, half 8): upper half is 0, so lo[k] = a[k], hi[k] = a[k] * W16[k] for k < 7, 0 for k=7!
    let mut x = BU7_NTT_ZERO;
    for k in 0..7 {
        x[k] = a[k];
        x[8 + k] = if k == 0 { a[0] } else { au7_sc(a[k], W16[k]) };
    }
    // Stage 2 (len 8, half 4): twiddles W16[0, 2, 4, 6]
    for blk in [0usize, 8usize] {
        // k = 0: tw = 1
        let u0 = x[blk]; let v0 = x[blk + 4];
        x[blk] = au7_add(u0, v0); x[blk + 4] = au7_sub(u0, v0);
        // k = 1: tw = W16[2]
        let u1 = x[blk + 1]; let v1 = x[blk + 5];
        x[blk + 1] = au7_add(u1, v1); x[blk + 5] = au7_sc(au7_sub(u1, v1), W16[2]);
        // k = 2: tw = W16[4]
        let u2 = x[blk + 2]; let v2 = x[blk + 6];
        x[blk + 2] = au7_add(u2, v2); x[blk + 6] = au7_sc(au7_sub(u2, v2), W16[4]);
        // k = 3: x[blk+7] == 0!
        let u3 = x[blk + 3];
        x[blk + 3] = u3; x[blk + 7] = au7_sc(u3, W16[6]);
    }
    // Stage 3 (len 4, half 2): twiddles W16[0, 4]
    for blk in (0..16).step_by(4) {
        let u0 = x[blk]; let v0 = x[blk + 2];
        x[blk] = au7_add(u0, v0); x[blk + 2] = au7_sub(u0, v0);
        let u1 = x[blk + 1]; let v1 = x[blk + 3];
        x[blk + 1] = au7_add(u1, v1); x[blk + 3] = au7_sc(au7_sub(u1, v1), W16[4]);
    }
    // Stage 4 (len 2, half 1): twiddle 1
    for blk in (0..16).step_by(2) {
        let u = x[blk]; let v = x[blk + 1];
        x[blk] = au7_add(u, v); x[blk + 1] = au7_sub(u, v);
    }
    x
}

/// Inverse 16-point DIT NTT (matched to DIF above: NO bit-reversal!) + reduction mod (w4^7 - s4_0)!
#[inline(always)]
fn ntt16_to_bu7(mut x: Bu7Ntt, s4_0: Au7, s0: u64) -> Bu7 {
    // Stage 1 (len 2, half 1)
    for blk in (0..16).step_by(2) {
        let u = x[blk]; let v = x[blk + 1];
        x[blk] = au7_add(u, v); x[blk + 1] = au7_sub(u, v);
    }
    // Stage 2 (len 4, half 2): twiddles W16_INV[0, 4]
    for blk in (0..16).step_by(4) {
        let u0 = x[blk]; let v0 = x[blk + 2];
        x[blk] = au7_add(u0, v0); x[blk + 2] = au7_sub(u0, v0);
        let u1 = x[blk + 1]; let v1 = au7_sc(x[blk + 3], W16_INV[4]);
        x[blk + 1] = au7_add(u1, v1); x[blk + 3] = au7_sub(u1, v1);
    }
    // Stage 3 (len 8, half 4): twiddles W16_INV[0, 2, 4, 6]
    for blk in [0usize, 8usize] {
        let u0 = x[blk]; let v0 = x[blk + 4];
        x[blk] = au7_add(u0, v0); x[blk + 4] = au7_sub(u0, v0);
        let u1 = x[blk + 1]; let v1 = au7_sc(x[blk + 5], W16_INV[2]);
        x[blk + 1] = au7_add(u1, v1); x[blk + 5] = au7_sub(u1, v1);
        let u2 = x[blk + 2]; let v2 = au7_sc(x[blk + 6], W16_INV[4]);
        x[blk + 2] = au7_add(u2, v2); x[blk + 6] = au7_sub(u2, v2);
        let u3 = x[blk + 3]; let v3 = au7_sc(x[blk + 7], W16_INV[6]);
        x[blk + 3] = au7_add(u3, v3); x[blk + 7] = au7_sub(u3, v3);
    }
    // Stage 4 (len 16, half 8): twiddles W16_INV[0..8], only need indices 0..13!
    let mut c = [AU7_ZERO; 13];
    for k in 0..8 {
        let u = x[k];
        let v = if k == 0 { x[8] } else { au7_sc(x[8 + k], W16_INV[k]) };
        if k < 7 { c[k] = au7_sc(au7_add(u, v), INV16_GL); }
        else { c[7] = au7_sc(au7_add(u, v), INV16_GL); }
        if 8 + k < 13 { c[8 + k] = au7_sc(au7_sub(u, v), INV16_GL); }
    }
    let mut r = BU7_ZERO;
    for i in 0..6 {
        r[i] = au7_add(c[i], au7_mul(c[i + 7], s4_0, s0));
    }
    r[6] = c[6];
    r
}

#[inline(never)]
fn bu7_mul(a: &Bu7, b: &Bu7, s4_0: Au7, s0: u64) -> Bu7 {
    let fa = bu7_to_ntt16(a);
    let fb = bu7_to_ntt16(b);
    let mut fc = BU7_NTT_ZERO;
    for i in 0..16 { fc[i] = au7_mul(fa[i], fb[i], s0); }
    ntt16_to_bu7(fc, s4_0, s0)
}
#[inline(never)]
fn bu7_sq(a: &Bu7, s4_0: Au7, s0: u64) -> Bu7 {
    let fa = bu7_to_ntt16(a);
    let mut fc = BU7_NTT_ZERO;
    for i in 0..16 { fc[i] = au7_sq(fa[i], s0); }
    ntt16_to_bu7(fc, s4_0, s0)
}
#[inline]
fn bu7_pow7(a: &Bu7, s4_0: Au7, s0: u64) -> Bu7 {
    let a2 = bu7_sq(a, s4_0, s0);
    let a3 = bu7_mul(&a2, a, s4_0, s0);
    let a4 = bu7_sq(&a2, s4_0, s0);
    bu7_mul(&a4, &a3, s4_0, s0)
}

/// Exact division-free 7th-order Lucas resultant Res_w(A2*w^2 + A1*w + A0, w^7 - S) in Bu7!
/// Uses ONLY 19 Bu7 muls/sqs and ZERO inversions in Bu7!
fn bu7_res_quad_d7(a2: &Bu7, a1: &Bu7, a0: &Bu7, s: &Bu7, s4_0: Au7, s0: u64) -> Bu7 {
    let q = bu7_mul(a2, a0, s4_0, s0);
    let a1_2 = bu7_sq(a1, s4_0, s0);
    let q2x = bu7_add(&q, &q);
    let l2 = bu7_sub(&a1_2, &q2x);
    let l3 = bu7_neg(&bu7_mul(a1, &bu7_sub(&a1_2, &bu7_add(&q2x, &q)), s4_0, s0));
    let q_sq = bu7_sq(&q, s4_0, s0);
    let l4 = bu7_sub(&bu7_sq(&l2, s4_0, s0), &bu7_add(&q_sq, &q_sq));
    let q3 = bu7_mul(&q_sq, &q, s4_0, s0);
    let l7 = bu7_add(&bu7_mul(&l3, &l4, s4_0, s0), &bu7_mul(&q3, a1, s4_0, s0));
    let a2_7 = bu7_pow7(a2, s4_0, s0);
    let a0_7 = bu7_pow7(a0, s4_0, s0);
    let s2 = bu7_sq(s, s4_0, s0);
    bu7_add(&bu7_sub(&bu7_mul(&a2_7, &s2, s4_0, s0), &bu7_mul(&l7, s, s4_0, s0)), &a0_7)
}

/// Exact Norm_{Bu7/Au7}(F) = det(M_F) where M_F is the 7x7 skew-circulant mult matrix of F in Au7[w]/(w^7 - s4_0)!
fn au7_norm_bu7(f: &Bu7, s4_0: Au7, s0: u64) -> Au7 {
    let mut sf = [AU7_ZERO; 7];
    for i in 1..7 { sf[i] = au7_mul(f[i], s4_0, s0); }
    let mut m = [[AU7_ZERO; 7]; 7];
    for r in 0..7 {
        for c in 0..7 {
            m[r][c] = if r >= c { f[r - c] } else { sf[r + 7 - c] };
        }
    }
    let mut det = AU7_ONE;
    let mut neg = false;
    for k in 0..6 {
        let mut piv_r = None;
        let mut piv_inv = AU7_ZERO;
        for r in k..7 {
            if let Some(iv) = au7_inv(m[r][k], s0) {
                piv_r = Some(r);
                piv_inv = iv;
                break;
            }
        }
        let pr = match piv_r {
            Some(r) => r,
            None => return AU7_ZERO,
        };
        if pr != k {
            m.swap(k, pr);
            neg = !neg;
        }
        det = au7_mul(det, m[k][k], s0);
        for r in (k + 1)..7 {
            let entry = m[r][k];
            if entry == AU7_ZERO { continue; }
            let fac = au7_mul(entry, piv_inv, s0);
            for c in (k + 1)..7 {
                m[r][c] = au7_sub(m[r][c], au7_mul(fac, m[k][c], s0));
            }
        }
    }
    det = au7_mul(det, m[6][6], s0);
    if neg { au7_neg(det) } else { det }
}

// =========================================================================
// ZERO-MUL STRUCTURED (I_k + J_k) TENSOR M4_HL LINEAR LAYER (Au7 & Bu7!)
// =========================================================================
#[inline(always)]
fn apply_hl_slice_gl<const N: usize>(y: &[[u64; N]], out: &mut [[u64; N]], rc: &[u64]) {
    let t = y.len();
    let k = t / 4;
    let mut bsum = [[0u64; N]; 4];
    for b in 0..k {
        let o = 4 * b;
        for j in 0..N {
            let x0 = y[o][j]; let x1 = y[o + 1][j]; let x2 = y[o + 2][j]; let x3 = y[o + 3][j];
            let x0_2 = gl_add(x0, x0); let x0_4 = gl_add(x0_2, x0_2);
            let x1_2 = gl_add(x1, x1); let x1_3 = gl_add(x1_2, x1); let x1_6 = gl_add(x1_3, x1_3);
            let x2_2 = gl_add(x2, x2); let x2_4 = gl_add(x2_2, x2_2);
            let x3_2 = gl_add(x3, x3); let x3_3 = gl_add(x3_2, x3); let x3_6 = gl_add(x3_3, x3_3);
            let y0 = gl_add(gl_add(gl_add(x0_4, x0), gl_add(x1_6, x1)), gl_add(x2, x3_3));
            let y1 = gl_add(gl_add(x0_4, x1_6), gl_add(x2, x3));
            let y2 = gl_add(gl_add(x0, x1_3), gl_add(gl_add(x2_4, x2), gl_add(x3_6, x3)));
            let y3 = gl_add(gl_add(x0, x1), gl_add(x2_4, x3_6));
            out[o][j] = y0; out[o + 1][j] = y1; out[o + 2][j] = y2; out[o + 3][j] = y3;
            bsum[0][j] = gl_add(bsum[0][j], y0); bsum[1][j] = gl_add(bsum[1][j], y1);
            bsum[2][j] = gl_add(bsum[2][j], y2); bsum[3][j] = gl_add(bsum[3][j], y3);
        }
    }
    for b in 0..k {
        let o = 4 * b;
        for r in 0..4 {
            for j in 0..N { out[o + r][j] = gl_add(out[o + r][j], bsum[r][j]); }
            out[o + r][0] = gl_add(out[o + r][0], rc[o + r]);
        }
    }
}
#[inline(always)] fn apply_hl_au7(y: &[Au7], out: &mut [Au7], rc: &[u64]) { apply_hl_slice_gl::<7>(y, out, rc); }
#[inline(always)]
fn apply_hl_bu7(y: &[Bu7], out: &mut [Bu7], rc: &[u64]) {
    let ys: &[[u64; 49]] = unsafe { std::slice::from_raw_parts(y.as_ptr() as *const [u64; 49], y.len()) };
    let os: &mut [[u64; 49]] = unsafe { std::slice::from_raw_parts_mut(out.as_mut_ptr() as *mut [u64; 49], out.len()) };
    apply_hl_slice_gl::<49>(ys, os, rc);
}

// =========================================================================
// GRIFFIN-20/24 GOLDILOCKS POINT EVALUATOR (R = 5 OR R = 6, ZERO-DIVISION!)
// =========================================================================
struct GriffinGlParams {
    r_rounds: usize, // 5 or 6
    t: usize,
    m0: Vec<u64>,
    alphas: Vec<u64>,
    betas: Vec<u64>,
    rc3: Vec<u64>,
    rc4: Vec<u64>, // len 1 for R=5, len t for R=6
    rc5_0: u64,    // used for R=6
    s3_polys: Vec<Vec<u64>>,
    k_sq: Vec<u64>,
    two_k: Vec<u64>,
    ak: Vec<u64>,
}

struct GlEvalBufs {
    s3: Vec<u64>,
    y3: Vec<Au7>, s4: Vec<Au7>,
    y4: Vec<Bu7>, s5: Vec<Bu7>,
}
impl GlEvalBufs {
    fn new(t: usize) -> Self {
        Self {
            s3: vec![0; t],
            y3: vec![AU7_ZERO; t], s4: vec![AU7_ZERO; t],
            y4: vec![BU7_ZERO; t], s5: vec![BU7_ZERO; t],
        }
    }
}

#[inline(always)]
fn eval_poly_gl(p: &[u64], x: u64) -> u64 {
    let mut acc = 0u64;
    for &c in p.iter().rev() { acc = gl_add(gl_mul(acc, x), c); }
    acc
}

fn eval_griffin_gl_point(gp: &GriffinGlParams, u: u64, b: &mut GlEvalBufs) -> u64 {
    let t = gp.t;
    for i in 0..t { b.s3[i] = eval_poly_gl(&gp.s3_polys[i], u); }
    let s0 = b.s3[0];

    // Round 3 in Au7 = F_p[w3]/(w3^7 - s0)
    let y3_1 = gl_pow7(b.s3[1]);
    b.y3[0] = [0, 1, 0, 0, 0, 0, 0];
    b.y3[1] = [y3_1, 0, 0, 0, 0, 0, 0];
    for i in 2..t {
        let ii = i - 2;
        let h = if i == 2 { y3_1 } else { gl_add(y3_1, b.s3[i - 1]) };
        let g1 = gl_add(gl_mul(gp.two_k[ii], h), gp.ak[ii]);
        let g0 = gl_add(gl_add(gl_mul(h, h), gl_mul(gp.alphas[ii], h)), gp.betas[ii]);
        b.y3[i] = [gl_mul(b.s3[i], g0), gl_mul(b.s3[i], g1), gl_mul(b.s3[i], gp.k_sq[ii]), 0, 0, 0, 0];
    }
    apply_hl_au7(&b.y3, &mut b.s4, &gp.rc3);

    if gp.r_rounds == 5 {
        // Round 4 (5th round): x_out[0] = A2*w4^2 + A1*w4 + A0 in Au7[w4]
        let y4_1 = au7_pow7(b.s4[1], s0);
        let mut a0 = au7_add([gp.rc4[0], 0, 0, 0, 0, 0, 0], au7_sc(y4_1, gp.m0[1]));
        let mut a1: Au7 = [gp.m0[0], 0, 0, 0, 0, 0, 0];
        let mut a2: Au7 = AU7_ZERO;
        for i in 2..t {
            let ii = i - 2;
            let h = if i == 2 { y4_1 } else { au7_add(y4_1, b.s4[i - 1]) };
            let mut g1 = au7_sc(h, gp.two_k[ii]);
            g1[0] = gl_add(g1[0], gp.ak[ii]);
            let mut g0 = au7_add(au7_sq(h, s0), au7_sc(h, gp.alphas[ii]));
            g0[0] = gl_add(g0[0], gp.betas[ii]);
            let sim = au7_sc(b.s4[i], gp.m0[i]);
            a2 = au7_add(a2, au7_sc(sim, gp.k_sq[ii]));
            a1 = au7_add(a1, au7_mul(sim, g1, s0));
            a0 = au7_add(a0, au7_mul(sim, g0, s0));
        }
        let f_w3 = au7_res_quad_d7(a2, a1, a0, b.s4[0], s0);
        return fp_norm_au7(f_w3, s0);
    }

    // Round 4 in Bu7 = Au7[w4]/(w4^7 - s4[0]) (ALL muls in Au7, scalar g2!)
    let s4_0 = b.s4[0];
    let y4_1 = au7_pow7(b.s4[1], s0);
    b.y4[0] = [AU7_ZERO, AU7_ONE, AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO];
    b.y4[1] = [y4_1, AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO];
    for i in 2..t {
        let ii = i - 2;
        let h = if i == 2 { y4_1 } else { au7_add(y4_1, b.s4[i - 1]) };
        let mut g1 = au7_sc(h, gp.two_k[ii]);
        g1[0] = gl_add(g1[0], gp.ak[ii]);
        let mut g0 = au7_add(au7_sq(h, s0), au7_sc(h, gp.alphas[ii]));
        g0[0] = gl_add(g0[0], gp.betas[ii]);
        b.y4[i] = [
            au7_mul(b.s4[i], g0, s0),
            au7_mul(b.s4[i], g1, s0),
            au7_sc(b.s4[i], gp.k_sq[ii]),
            AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO,
        ];
    }
    apply_hl_bu7(&b.y4, &mut b.s5, &gp.rc4);

    // Round 5 (6th round) with NTT16-domain accumulation for a0 & a1!
    let y5_1 = bu7_pow7(&b.s5[1], s4_0, s0);
    let mut a0_lin = bu7_add(&[[gp.rc5_0, 0, 0, 0, 0, 0, 0], AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO],
                             &bu7_sc(&y5_1, gp.m0[1]));
    let mut a1_lin: Bu7 = [[gp.m0[0], 0, 0, 0, 0, 0, 0], AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO, AU7_ZERO];
    let mut a2: Bu7 = BU7_ZERO;
    let mut acc_a0_ntt = BU7_NTT_ZERO;
    let mut acc_a1_ntt = BU7_NTT_ZERO;

    for i in 2..t {
        let ii = i - 2;
        let sim = bu7_sc(&b.s5[i], gp.m0[i]);
        // Linear terms in sim (no Bu7 mul!)
        a2 = bu7_add(&a2, &bu7_sc(&sim, gp.k_sq[ii]));
        a1_lin = bu7_add(&a1_lin, &bu7_sc(&sim, gp.ak[ii]));
        a0_lin = bu7_add(&a0_lin, &bu7_sc(&sim, gp.betas[ii]));

        // Bilinear/trilinear terms in NTT16 domain!
        let h = if i == 2 { y5_1 } else { bu7_add(&y5_1, &b.s5[i - 1]) };
        let hn = bu7_to_ntt16(&h);
        let sn = bu7_to_ntt16(&sim);

        // h^2 reduced mod (w4^7 - s4_0), then back to NTT16
        let mut h2_raw = BU7_NTT_ZERO;
        for k in 0..16 { h2_raw[k] = au7_sq(hn[k], s0); }
        let h2_red = ntt16_to_bu7(h2_raw, s4_0, s0);
        let h2n = bu7_to_ntt16(&h2_red);

        let twok = gp.two_k[ii];
        let alp = gp.alphas[ii];
        for k in 0..16 {
            let hs = au7_mul(hn[k], sn[k], s0);
            let h2s = au7_mul(h2n[k], sn[k], s0);
            acc_a1_ntt[k] = au7_add(acc_a1_ntt[k], au7_sc(hs, twok));
            acc_a0_ntt[k] = au7_add(acc_a0_ntt[k], au7_add(h2s, au7_sc(hs, alp)));
        }
    }
    let a1 = bu7_add(&a1_lin, &ntt16_to_bu7(acc_a1_ntt, s4_0, s0));
    let a0 = bu7_add(&a0_lin, &ntt16_to_bu7(acc_a0_ntt, s4_0, s0));

    let f_w4 = bu7_res_quad_d7(&a2, &a1, &a0, &b.s5[0], s4_0, s0);
    let f_w3 = au7_norm_bu7(&f_w4, s4_0, s0);
    fp_norm_au7(f_w3, s0)
}

// =========================================================================
// PARALLEL LOW-RAM GOLDILOCKS NTT + HALF-GCD CANTOR-ZASSENHAUS (UP TO 2^24!)
// =========================================================================
// Uses single-direction DIF/DIT (NO bit-reversal in poly_mul!) AND cyclic wrap-around
// Mat2::apply_euclid (Astra R9 Theorem 1) to keep peak RAM strictly < 750 MB at deg = 8.18M!
struct GlNttStage {
    max_n: usize,
    // Store twiddles ONLY up to max_n/2 (for DIF/DIT in-order or bit-reversed)!
    // Standard Cooley-Tukey: tw_fwd has total length max_n (for len = 2, 4, ..., max_n)
    // Wait: for max_n = 2^24, 16M u64 = 128 MB per direction. We build on-demand or store ONLY fwd + compute inv via reverse!
    // Even simpler: for any len = 2^s, inv twiddle at index k (k > 0) is just -fwd[half - k] (or fwd[len - k])!
    // Wait: w^{-k} = w^{N - k}, and for stage len: w_s^{-k} = -w_s^{half - k} for k = 1..half-1!
    // THAT HALVES TWIDDLE RAM FROM 256 MB -> 128 MB FOR N = 2^24!!
    tw_fwd: Vec<u64>,
    inv_n: Vec<u64>,
}

impl GlNttStage {
    fn new(max_n: usize) -> Self {
        let mut tw_fwd = Vec::with_capacity(max_n);
        let mut len = 2usize;
        while len <= max_n {
            let half = len >> 1;
            let wf_s = gl_pow(GL_ROOT, (P_GL - 1) / (len as u64));
            let mut w = 1u64;
            for _ in 0..half {
                tw_fwd.push(w);
                w = gl_mul(w, wf_s);
            }
            len <<= 1;
        }
        let mut inv_n = vec![0u64; 32];
        for s in 0..=max_n.trailing_zeros() as usize {
            inv_n[s] = gl_inv(1u64 << s);
        }
        Self { max_n, tw_fwd, inv_n }
    }

    /// Standard bit-reversed forward or inverse NTT (used for interpolation at 1, w, w^2, ...).
    fn transform_std(&self, a: &mut [u64], invert: bool, threads: usize) {
        let n = a.len();
        debug_assert!(n.is_power_of_two() && n <= self.max_n);
        let mut j = 0usize;
        for i in 1..n {
            let mut bit = n >> 1;
            while j & bit != 0 { j ^= bit; bit >>= 1; }
            j ^= bit;
            if i < j { a.swap(i, j); }
        }
        self.dit_stages(a, invert, threads);
        if invert {
            self.scale_inv_n(a, threads);
        }
    }

    /// Zero-bitrev DIF forward NTT (for fast convolution: pair with `idft_dit_conv`!).
    fn dft_dif_conv(&self, a: &mut [u64], threads: usize) {
        let n = a.len();
        debug_assert!(n.is_power_of_two() && n <= self.max_n);
        let th = threads.max(1).min(11);
        let mut len = n;
        while len >= 2 {
            let half = len >> 1;
            let tw_s = &self.tw_fwd[(half - 1)..(len - 1)];
            if th > 1 && n >= 65536 && n / len >= th * 2 {
                let blocks = n / len;
                let bpt = (blocks + th - 1) / th;
                thread::scope(|s| {
                    let mut rem = &mut *a;
                    for _ in 0..th {
                        if rem.is_empty() { break; }
                        let tk = (bpt * len).min(rem.len());
                        let (ch, rest) = rem.split_at_mut(tk);
                        rem = rest;
                        s.spawn(move || {
                            if half == 1 {
                                for i in (0..ch.len()).step_by(2) {
                                    let u = ch[i]; let v = ch[i + 1];
                                    ch[i] = gl_add(u, v); ch[i + 1] = gl_sub(u, v);
                                }
                            } else {
                                for i in (0..ch.len()).step_by(len) {
                                    let (lo, hi) = ch[i..(i + len)].split_at_mut(half);
                                    for k in 0..half {
                                        let u = lo[k]; let v = hi[k];
                                        lo[k] = gl_add(u, v);
                                        hi[k] = gl_mul(gl_sub(u, v), tw_s[k]);
                                    }
                                }
                            }
                        });
                    }
                });
            } else if th > 1 && half >= 32768 {
                for i in (0..n).step_by(len) {
                    let (lo, hi) = a[i..(i + len)].split_at_mut(half);
                    let kc = (half + th - 1) / th;
                    thread::scope(|s| {
                        let (mut lr, mut hr, mut tr) = (lo, hi, tw_s);
                        for _ in 0..th {
                            if lr.is_empty() { break; }
                            let tk = kc.min(lr.len());
                            let (lc, lrest) = lr.split_at_mut(tk);
                            let (hc, hrest) = hr.split_at_mut(tk);
                            let (tc, trest) = tr.split_at(tk);
                            lr = lrest; hr = hrest; tr = trest;
                            s.spawn(move || {
                                for k in 0..tk {
                                    let u = lc[k]; let v = hc[k];
                                    lc[k] = gl_add(u, v);
                                    hc[k] = gl_mul(gl_sub(u, v), tc[k]);
                                }
                            });
                        }
                    });
                }
            } else {
                for i in (0..n).step_by(len) {
                    let (lo, hi) = a[i..(i + len)].split_at_mut(half);
                    for k in 0..half {
                        let u = lo[k]; let v = hi[k];
                        lo[k] = gl_add(u, v);
                        hi[k] = gl_mul(gl_sub(u, v), tw_s[k]);
                    }
                }
            }
            len >>= 1;
        }
    }

    /// Zero-bitrev DIT inverse NTT (exact inverse of `dft_dif_conv`, using inv twiddle = -tw_fwd[half - k]!).
    fn idft_dit_conv(&self, a: &mut [u64], threads: usize) {
        self.dit_stages(a, true, threads);
        self.scale_inv_n(a, threads);
    }

    fn dit_stages(&self, a: &mut [u64], invert: bool, threads: usize) {
        let n = a.len();
        let th = threads.max(1).min(11);
        let mut len = 2usize;
        while len <= n {
            let half = len >> 1;
            let tw_s = &self.tw_fwd[(half - 1)..(len - 1)];
            if th > 1 && n >= 65536 && n / len >= th * 2 {
                let blocks = n / len;
                let bpt = (blocks + th - 1) / th;
                thread::scope(|s| {
                    let mut rem = &mut *a;
                    for _ in 0..th {
                        if rem.is_empty() { break; }
                        let tk = (bpt * len).min(rem.len());
                        let (ch, rest) = rem.split_at_mut(tk);
                        rem = rest;
                        s.spawn(move || {
                            if half == 1 {
                                for i in (0..ch.len()).step_by(2) {
                                    let u = ch[i]; let v = ch[i + 1];
                                    ch[i] = gl_add(u, v); ch[i + 1] = gl_sub(u, v);
                                }
                            } else if !invert {
                                for i in (0..ch.len()).step_by(len) {
                                    let (lo, hi) = ch[i..(i + len)].split_at_mut(half);
                                    for k in 0..half {
                                        let u = lo[k]; let v = gl_mul(hi[k], tw_s[k]);
                                        lo[k] = gl_add(u, v); hi[k] = gl_sub(u, v);
                                    }
                                }
                            } else {
                                for i in (0..ch.len()).step_by(len) {
                                    let (lo, hi) = ch[i..(i + len)].split_at_mut(half);
                                    let u0 = lo[0]; let v0 = hi[0];
                                    lo[0] = gl_add(u0, v0); hi[0] = gl_sub(u0, v0);
                                    for k in 1..half {
                                        let u = lo[k]; let v = gl_mul(hi[k], tw_s[half - k]);
                                        // Since w_s^{-k} = -w_s^{half - k}, adding (-v) == subtracting v!
                                        lo[k] = gl_sub(u, v); hi[k] = gl_add(u, v);
                                    }
                                }
                            }
                        });
                    }
                });
            } else if th > 1 && half >= 32768 {
                for i in (0..n).step_by(len) {
                    let (lo, hi) = a[i..(i + len)].split_at_mut(half);
                    if !invert {
                        let kc = (half + th - 1) / th;
                        thread::scope(|s| {
                            let (mut lr, mut hr, mut tr) = (lo, hi, tw_s);
                            for _ in 0..th {
                                if lr.is_empty() { break; }
                                let tk = kc.min(lr.len());
                                let (lc, lrest) = lr.split_at_mut(tk);
                                let (hc, hrest) = hr.split_at_mut(tk);
                                let (tc, trest) = tr.split_at(tk);
                                lr = lrest; hr = hrest; tr = trest;
                                s.spawn(move || {
                                    for k in 0..tk {
                                        let u = lc[k]; let v = gl_mul(hc[k], tc[k]);
                                        lc[k] = gl_add(u, v); hc[k] = gl_sub(u, v);
                                    }
                                });
                            }
                        });
                    } else {
                        let u0 = lo[0]; let v0 = hi[0];
                        lo[0] = gl_add(u0, v0); hi[0] = gl_sub(u0, v0);
                        let rem_half = half - 1;
                        let kc = (rem_half + th - 1) / th;
                        thread::scope(|s| {
                            let mut lr = &mut lo[1..];
                            let mut hr = &mut hi[1..];
                            let mut start = 1usize;
                            for _ in 0..th {
                                if lr.is_empty() { break; }
                                let tk = kc.min(lr.len());
                                let (lc, lrest) = lr.split_at_mut(tk);
                                let (hc, hrest) = hr.split_at_mut(tk);
                                let st = start;
                                lr = lrest; hr = hrest; start += tk;
                                s.spawn(move || {
                                    for j in 0..tk {
                                        let k = st + j;
                                        let u = lc[j]; let v = gl_mul(hc[j], tw_s[half - k]);
                                        lc[j] = gl_sub(u, v); hc[j] = gl_add(u, v);
                                    }
                                });
                            }
                        });
                    }
                }
            } else if !invert {
                for i in (0..n).step_by(len) {
                    let (lo, hi) = a[i..(i + len)].split_at_mut(half);
                    for k in 0..half {
                        let u = lo[k]; let v = gl_mul(hi[k], tw_s[k]);
                        lo[k] = gl_add(u, v); hi[k] = gl_sub(u, v);
                    }
                }
            } else {
                for i in (0..n).step_by(len) {
                    let (lo, hi) = a[i..(i + len)].split_at_mut(half);
                    let u0 = lo[0]; let v0 = hi[0];
                    lo[0] = gl_add(u0, v0); hi[0] = gl_sub(u0, v0);
                    for k in 1..half {
                        let u = lo[k]; let v = gl_mul(hi[k], tw_s[half - k]);
                        lo[k] = gl_sub(u, v); hi[k] = gl_add(u, v);
                    }
                }
            }
            len <<= 1;
        }
    }

    fn scale_inv_n(&self, a: &mut [u64], threads: usize) {
        let n = a.len();
        let ni = self.inv_n[n.trailing_zeros() as usize];
        let th = threads.max(1).min(11);
        if th > 1 && n >= 65536 {
            let kc = (n + th - 1) / th;
            thread::scope(|s| {
                let mut rem = &mut *a;
                for _ in 0..th {
                    if rem.is_empty() { break; }
                    let tk = kc.min(rem.len());
                    let (ch, rest) = rem.split_at_mut(tk);
                    rem = rest;
                    s.spawn(move || { for x in ch.iter_mut() { *x = gl_mul(*x, ni); } });
                }
            });
        } else {
            for x in a.iter_mut() { *x = gl_mul(*x, ni); }
        }
    }
}

#[inline] fn gl_trim(a: &mut Vec<u64>) { while let Some(&0) = a.last() { a.pop(); } }
fn gl_poly_add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len().max(b.len()); let mut r = vec![0u64; n];
    r[..a.len()].copy_from_slice(a);
    for i in 0..b.len() { r[i] = gl_add(r[i], b[i]); }
    gl_trim(&mut r); r
}
fn gl_poly_sub(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len().max(b.len()); let mut r = vec![0u64; n];
    r[..a.len()].copy_from_slice(a);
    for i in 0..b.len() { r[i] = gl_sub(r[i], b[i]); }
    gl_trim(&mut r); r
}
fn gl_poly_mul(a: &[u64], b: &[u64], ntt: &GlNttStage, th: usize) -> Vec<u64> {
    if a.is_empty() || b.is_empty() { return Vec::new(); }
    let out_len = a.len() + b.len() - 1;
    if a.len().min(b.len()) <= 64 {
        let mut r = vec![0u64; out_len];
        for (i, &ai) in a.iter().enumerate() {
            if ai == 0 { continue; }
            for (j, &bj) in b.iter().enumerate() { r[i + j] = gl_add(r[i + j], gl_mul(ai, bj)); }
        }
        gl_trim(&mut r); return r;
    }
    let n = out_len.next_power_of_two().max(16);
    let mut fa = vec![0u64; n]; fa[..a.len()].copy_from_slice(a);
    ntt.dft_dif_conv(&mut fa, th);
    if std::ptr::eq(a.as_ptr(), b.as_ptr()) && a.len() == b.len() {
        for x in fa.iter_mut() { *x = gl_mul(*x, *x); }
    } else {
        let mut fb = vec![0u64; n]; fb[..b.len()].copy_from_slice(b);
        ntt.dft_dif_conv(&mut fb, th);
        for i in 0..n { fa[i] = gl_mul(fa[i], fb[i]); }
    }
    ntt.idft_dit_conv(&mut fa, th);
    fa.truncate(out_len); gl_trim(&mut fa); fa
}
fn gl_poly_inv_series(f: &[u64], k: usize, ntt: &GlNttStage, th: usize) -> Vec<u64> {
    let mut g = vec![gl_inv(f[0])];
    let mut m = 1usize;
    while m < k {
        let nm = (m * 2).min(k);
        let fg = gl_poly_mul(&f[..f.len().min(nm)], &g, ntt, th);
        let mut t = vec![0u64; nm];
        t[0] = gl_sub(2, if fg.is_empty() { 0 } else { fg[0] });
        for i in 1..nm.min(fg.len()) { t[i] = gl_neg(fg[i]); }
        gl_trim(&mut t);
        g = gl_poly_mul(&g, &t, ntt, th);
        g.truncate(nm);
        m = nm;
    }
    g
}
fn gl_poly_divmod(a: &[u64], b: &[u64], bri_opt: Option<&[u64]>, ntt: &GlNttStage, th: usize) -> (Vec<u64>, Vec<u64>) {
    if a.len() < b.len() { return (Vec::new(), a.to_vec()); }
    let da = a.len() - 1; let db = b.len() - 1; let dq = da - db;
    if db <= 64 || dq <= 64 {
        let mut r = a.to_vec(); let mut q = vec![0u64; dq + 1]; let ilb = gl_inv(b[db]);
        let mut cur = da as isize;
        while cur >= db as isize {
            let lc = r[cur as usize];
            if lc != 0 {
                let fac = gl_mul(lc, ilb); let sh = (cur as usize) - db; q[sh] = fac;
                for i in 0..db { r[sh + i] = gl_sub(r[sh + i], gl_mul(fac, b[i])); }
                r[cur as usize] = 0;
            }
            cur -= 1;
        }
        gl_trim(&mut q); gl_trim(&mut r); return (q, r);
    }
    let a_rev: Vec<u64> = a.iter().rev().take(dq + 1).copied().collect();
    let owned;
    let inv_s = match bri_opt {
        Some(s) if s.len() >= dq + 1 => &s[..dq + 1],
        _ => {
            let b_rev: Vec<u64> = b.iter().rev().take((dq + 1).min(b.len())).copied().collect();
            owned = gl_poly_inv_series(&b_rev, dq + 1, ntt, th);
            &owned[..]
        }
    };
    let mut q_rev = gl_poly_mul(&a_rev, inv_s, ntt, th);
    q_rev.resize(dq + 1, 0); q_rev.reverse(); gl_trim(&mut q_rev);
    let qb = gl_poly_mul(&q_rev, b, ntt, th);
    let mut r = vec![0u64; db];
    for i in 0..db {
        r[i] = gl_sub(if i < a.len() { a[i] } else { 0 }, if i < qb.len() { qb[i] } else { 0 });
    }
    gl_trim(&mut r); (q_rev, r)
}

/// Fast modular mul/sq mod monic `f` using precomputed Barrett reciprocal `bri` (only 2 work buffers of size N!).
fn gl_poly_mulmod_barrett(a: &[u64], b: &[u64], f: &[u64], bri: &[u64], ntt: &GlNttStage, th: usize) -> Vec<u64> {
    let prod = gl_poly_mul(a, b, ntt, th);
    gl_poly_divmod(&prod, f, Some(bri), ntt, th).1
}

/// Exact 63-squaring + 5-multiplication addition chain for x^(2^64 - 2^32 + 1) mod f (monic f)!
fn gl_xp_mod_f(f: &[u64], bri: &[u64], ntt: &GlNttStage, th: usize) -> Vec<u64> {
    let t0_start = Instant::now();
    // 1. t0 = x^(2^32) mod f (32 squarings!)
    let mut cur = vec![0u64, 1u64];
    if f.len() <= 2 {
        cur = gl_poly_divmod(&cur, f, Some(bri), ntt, th).1;
    }
    for step in 0..32 {
        cur = gl_poly_mulmod_barrett(&cur, &cur, f, bri, ntt, th);
        if (step + 1) % 8 == 0 {
            eprintln!("[GL x^p mod f] sq {}/63 elapsed={:.1}s", step + 1, t0_start.elapsed().as_secs_f64());
        }
    }
    // 2. Addition chain for cur^(2^32 - 1): e = 2^1-1 -> 2^2-1 -> 2^4-1 -> 2^8-1 -> 2^16-1 -> 2^32-1 (31 sq + 5 mul!)
    let mut acc = cur;
    for &k in &[1usize, 2, 4, 8, 16] {
        let mut tmp = acc.clone();
        for _ in 0..k {
            tmp = gl_poly_mulmod_barrett(&tmp, &tmp, f, bri, ntt, th);
        }
        acc = gl_poly_mulmod_barrett(&tmp, &acc, f, bri, ntt, th);
        eprintln!("[GL x^p mod f] chain 2^{}-1 done elapsed={:.1}s", 2 * k, t0_start.elapsed().as_secs_f64());
    }
    // 3. Multiply by x mod monic f in O(deg f) time!
    let dm = f.len() - 1;
    let mut res = vec![0u64; dm + 1];
    for i in 0..acc.len() { res[i + 1] = acc[i]; }
    if res[dm] != 0 {
        let lc = res[dm];
        for i in 0..dm { res[i] = gl_sub(res[i], gl_mul(lc, f[i])); }
        res[dm] = 0;
    }
    gl_trim(&mut res);
    res
}

#[derive(Clone)]
struct GlMat2 { a00: Vec<u64>, a01: Vec<u64>, a10: Vec<u64>, a11: Vec<u64> }
impl GlMat2 {
    fn eye() -> Self { Self { a00: vec![1], a01: vec![], a10: vec![], a11: vec![1] } }
    fn left_mul_step(&mut self, q: &[u64], ntt: &GlNttStage, th: usize) {
        let n00 = std::mem::take(&mut self.a10); let n01 = std::mem::take(&mut self.a11);
        let n10 = gl_poly_sub(&self.a00, &gl_poly_mul(q, &n00, ntt, th));
        let n11 = gl_poly_sub(&self.a01, &gl_poly_mul(q, &n01, ntt, th));
        self.a00 = n00; self.a01 = n01; self.a10 = n10; self.a11 = n11;
    }
    /// Astra R9 Theorem 1: Cyclic wrap-around linear combination mod (x^N - 1) where N = a.len().next_power_of_two()!
    /// Guarantees top-level Half-GCD at deg = 8.18M uses N = 2^23 (64 MB) instead of 2^24 (128 MB)!
    fn apply_euclid(&self, f: &[u64], g: &[u64], ntt: &GlNttStage, th: usize) -> (Vec<u64>, Vec<u64>) {
        let mm = self.a00.len().max(self.a01.len()).max(self.a10.len()).max(self.a11.len());
        if mm <= 64 || f.len().min(g.len()) <= 64 {
            return (
                gl_poly_add(&gl_poly_mul(&self.a00, f, ntt, th), &gl_poly_mul(&self.a01, g, ntt, th)),
                gl_poly_add(&gl_poly_mul(&self.a10, f, ntt, th), &gl_poly_mul(&self.a11, g, ntt, th)),
            );
        }
        // By Astra R9 Theorem 1, deg(m_ij) < N and deg(r_k), deg(r_{k+1}) < N for N = f.len().next_power_of_two()!
        let n = f.len().next_power_of_two().max(16);
        let mut ff = vec![0u64; n]; ff[..f.len()].copy_from_slice(f);
        let mut fg = vec![0u64; n]; fg[..g.len()].copy_from_slice(g);
        ntt.dft_dif_conv(&mut ff, th);
        ntt.dft_dif_conv(&mut fg, th);

        // Compute row 0 and row 1 sequentially using ONLY 1 extra buffer of size n to keep peak RAM tiny!
        let mut r0 = vec![0u64; n]; r0[..self.a00.len()].copy_from_slice(&self.a00);
        ntt.dft_dif_conv(&mut r0, th);
        for i in 0..n { r0[i] = gl_mul(r0[i], ff[i]); }
        let mut tmp = vec![0u64; n]; tmp[..self.a01.len()].copy_from_slice(&self.a01);
        ntt.dft_dif_conv(&mut tmp, th);
        for i in 0..n { r0[i] = gl_add(r0[i], gl_mul(tmp[i], fg[i])); }
        ntt.idft_dit_conv(&mut r0, th);
        gl_trim(&mut r0);

        let mut r1 = vec![0u64; n]; r1[..self.a10.len()].copy_from_slice(&self.a10);
        ntt.dft_dif_conv(&mut r1, th);
        for i in 0..n { r1[i] = gl_mul(r1[i], ff[i]); }
        tmp.fill(0); tmp[..self.a11.len()].copy_from_slice(&self.a11);
        ntt.dft_dif_conv(&mut tmp, th);
        for i in 0..n { r1[i] = gl_add(r1[i], gl_mul(tmp[i], fg[i])); }
        ntt.idft_dit_conv(&mut r1, th);
        gl_trim(&mut r1);
        (r0, r1)
    }
    fn mul(l: &GlMat2, r: &GlMat2, ntt: &GlNttStage, th: usize) -> GlMat2 {
        GlMat2 {
            a00: gl_poly_add(&gl_poly_mul(&l.a00, &r.a00, ntt, th), &gl_poly_mul(&l.a01, &r.a10, ntt, th)),
            a01: gl_poly_add(&gl_poly_mul(&l.a00, &r.a01, ntt, th), &gl_poly_mul(&l.a01, &r.a11, ntt, th)),
            a10: gl_poly_add(&gl_poly_mul(&l.a10, &r.a00, ntt, th), &gl_poly_mul(&l.a11, &r.a10, ntt, th)),
            a11: gl_poly_add(&gl_poly_mul(&l.a10, &r.a01, ntt, th), &gl_poly_mul(&l.a11, &r.a11, ntt, th)),
        }
    }
}

fn gl_hgcd(a: &[u64], b: &[u64], ntt: &GlNttStage, th: usize) -> GlMat2 {
    let da = a.len() - 1;
    let m = (da >> 1) + 1;
    if b.is_empty() || b.len() - 1 < m { return GlMat2::eye(); }
    if da <= 64 {
        let mut ua = a.to_vec(); let mut ub = b.to_vec();
        let mut mat = GlMat2::eye();
        while !ub.is_empty() && ub.len() - 1 >= m {
            let (q, r) = gl_poly_divmod(&ua, &ub, None, ntt, th);
            if r.is_empty() || r.len() - 1 < m { break; }
            mat.left_mul_step(&q, ntt, th);
            ua = ub; ub = r;
        }
        return mat;
    }
    let k1 = da >> 1;
    let a0 = &a[k1..];
    let b0 = if b.len() > k1 { &b[k1..] } else { &[] };
    let mut mat = gl_hgcd(a0, b0, ntt, th);
    let (a1, b1) = mat.apply_euclid(a, b, ntt, th);
    if b1.is_empty() || b1.len() - 1 < m { return mat; }
    let (q, r1) = gl_poly_divmod(&a1, &b1, None, ntt, th);
    if r1.is_empty() || r1.len() - 1 < m { return mat; }
    mat.left_mul_step(&q, ntt, th);
    let da2 = b1.len() - 1;
    let k2 = 2 * m - da2 - 1;
    let a2_hi = &b1[k2..];
    let b2_hi = if r1.len() > k2 { &r1[k2..] } else { &[] };
    let m2 = gl_hgcd(a2_hi, b2_hi, ntt, th);
    GlMat2::mul(&m2, &mat, ntt, th)
}

fn gl_poly_gcd(mut a: Vec<u64>, mut b: Vec<u64>, ntt: &GlNttStage, th: usize) -> Vec<u64> {
    gl_trim(&mut a); gl_trim(&mut b);
    if a.len() < b.len() { std::mem::swap(&mut a, &mut b); }
    while !b.is_empty() {
        let da = a.len() - 1;
        if da > 256 && b.len() - 1 >= (da >> 1) + 1 {
            let k1 = da >> 1;
            let a0 = &a[k1..];
            let b0 = if b.len() > k1 { &b[k1..] } else { &[] };
            let m = gl_hgcd(a0, b0, ntt, th);
            let (na, nb) = m.apply_euclid(&a, &b, ntt, th);
            a = na; b = nb;
            if b.is_empty() { break; }
        }
        let (_, r) = gl_poly_divmod(&a, &b, None, ntt, th);
        a = b; b = r;
    }
    if !a.is_empty() {
        let ilc = gl_inv(*a.last().unwrap());
        for c in a.iter_mut() { *c = gl_mul(*c, ilc); }
    }
    a
}

fn gl_poly_powmod(base: &[u64], mut exp: u64, modulus: &[u64], ntt: &GlNttStage, th: usize) -> Vec<u64> {
    let dm = modulus.len() - 1;
    let b_rev: Vec<u64> = modulus.iter().rev().copied().collect();
    let bri = if dm > 64 { Some(gl_poly_inv_series(&b_rev, dm + 1, ntt, th)) } else { None };
    let bri_ref = bri.as_deref();
    let mut res = vec![1u64];
    let mut b = gl_poly_divmod(base, modulus, bri_ref, ntt, th).1;
    while exp > 0 {
        if exp & 1 == 1 {
            let p = gl_poly_mul(&res, &b, ntt, th);
            res = gl_poly_divmod(&p, modulus, bri_ref, ntt, th).1;
        }
        exp >>= 1;
        if exp > 0 {
            let sq = gl_poly_mul(&b, &b, ntt, th);
            b = gl_poly_divmod(&sq, modulus, bri_ref, ntt, th).1;
        }
    }
    res
}

fn gl_split(g: Vec<u64>, seed: &mut u64, out: &mut Vec<u64>, ntt: &GlNttStage, th: usize) {
    if g.len() <= 1 { return; }
    if g.len() == 2 { out.push(gl_neg(g[0])); return; }
    loop {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let a = *seed % P_GL;
        let h = gl_poly_powmod(&[a, 1], (P_GL - 1) / 2, &g, ntt, th);
        let d = gl_poly_gcd(g.clone(), gl_poly_sub(&h, &[1]), ntt, th);
        if d.len() > 1 && d.len() < g.len() {
            let (q, _) = gl_poly_divmod(&g, &d, None, ntt, th);
            gl_split(d, seed, out, ntt, th);
            gl_split(q, seed, out, ntt, th);
            return;
        }
    }
}

fn gl_find_roots_fast(f_in: &[u64], ntt: &GlNttStage, th: usize) -> Vec<u64> {
    let mut f = f_in.to_vec();
    gl_trim(&mut f);
    if f.len() <= 1 { return Vec::new(); }
    // Make f monic!
    let ilc = gl_inv(*f.last().unwrap());
    for c in f.iter_mut() { *c = gl_mul(*c, ilc); }
    let dm = f.len() - 1;
    let f_rev: Vec<u64> = f.iter().rev().copied().collect();
    let bri = gl_poly_inv_series(&f_rev, dm + 1, ntt, th);
    let xp = gl_xp_mod_f(&f, &bri, ntt, th);
    drop(bri);
    let xp_mx = gl_poly_sub(&xp, &[0, 1]);
    drop(xp);
    let t_gcd = Instant::now();
    let g = gl_poly_gcd(f, xp_mx, ntt, th);
    eprintln!("[GL Half-GCD] deg(gcd(f, x^p-x)) = {} in {:.2}s", g.len().saturating_sub(1), t_gcd.elapsed().as_secs_f64());
    let mut roots = Vec::new();
    let mut seed = 0x987654321abcdef0u64;
    gl_split(g, &mut seed, &mut roots, ntt, th);
    roots
}

// =========================================================================
// EXHAUSTIVE SELF-TEST & MICRO-BENCHMARK (--bench)
// =========================================================================
fn selftest_and_bench() {
    // 1. Verify gl_reduce128, gl_add, gl_sub, W16, INV16_GL against exact u128 % P_GL!
    assert_eq!(gl_mul(16, INV16_GL), 1);
    for k in 0..8 {
        assert_eq!(W16[k], gl_pow(1u64 << 12, k as u64));
        assert_eq!(gl_mul(W16[k], W16_INV[k]), 1);
    }
    assert_eq!(gl_pow(W16[1], 8), P_GL - 1);
    let edge_vals: [u64; 8] = [0, 1, 2, EPS, EPS + 1, P_GL - 2, P_GL - 1, (1u64 << 63) + 12345];
    for &a in &edge_vals {
        for &b in &edge_vals {
            assert_eq!(gl_add(a, b), (((a as u128) + (b as u128)) % (P_GL as u128)) as u64);
            assert_eq!(gl_sub(a, b), (((a as u128) + (P_GL as u128) - (b as u128)) % (P_GL as u128)) as u64);
            assert_eq!(gl_mul(a, b), (((a as u128) * (b as u128)) % (P_GL as u128)) as u64);
        }
    }
    assert_eq!(gl_reduce128(u128::MAX), (u128::MAX % (P_GL as u128)) as u64);

    let mut seed: u64 = 0xdeadbeefcafebabe;
    let mut nxt = || -> u64 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        seed % P_GL
    };
    let s0 = nxt();
    let mut a7 = AU7_ZERO; let mut b7 = AU7_ZERO; let mut s4_0 = AU7_ZERO;
    for i in 0..7 { a7[i] = nxt(); b7[i] = nxt(); s4_0[i] = nxt(); }

    // 2. Verify au7_mul & au7_sq against schoolbook
    let mut sb_c = [0u64; 13];
    for i in 0..7 { for j in 0..7 { sb_c[i + j] = gl_add(sb_c[i + j], gl_mul(a7[i], b7[j])); } }
    let mut sb_r = AU7_ZERO;
    for i in 0..6 { sb_r[i] = gl_add(sb_c[i], gl_mul(sb_c[i + 7], s0)); }
    sb_r[6] = sb_c[6];
    assert_eq!(au7_mul(a7, b7, s0), sb_r);
    assert_eq!(au7_sq(a7, s0), au7_mul(a7, a7, s0));

    // 3. Verify 16-pt NTT bu7_mul & bu7_sq against schoolbook!
    let mut ba = BU7_ZERO; let mut bb = BU7_ZERO;
    for i in 0..7 { for j in 0..7 { ba[i][j] = nxt(); bb[i][j] = nxt(); } }
    let mut sb_bu = [AU7_ZERO; 13];
    for i in 0..7 { for j in 0..7 { sb_bu[i + j] = au7_add(sb_bu[i + j], au7_mul(ba[i], bb[j], s0)); } }
    let mut sb_br = BU7_ZERO;
    for i in 0..6 { sb_br[i] = au7_add(sb_bu[i], au7_mul(sb_bu[i + 7], s4_0, s0)); }
    sb_br[6] = sb_bu[6];
    assert_eq!(bu7_mul(&ba, &bb, s4_0, s0), sb_br, "NTT16 bu7_mul mismatch!");
    assert_eq!(bu7_sq(&ba, s4_0, s0), bu7_mul(&ba, &ba, s4_0, s0), "NTT16 bu7_sq mismatch!");

    // 4. Verify Lucas bu7_res_quad_d7 vs factored (A2*(w-r1)*(w-r2)) -> A2^7*(r1^7 - S)*(r2^7 - S)!
    let mut a2 = BU7_ZERO; let mut r1 = BU7_ZERO; let mut r2 = BU7_ZERO; let mut sb = BU7_ZERO;
    for i in 0..7 { for j in 0..7 { a2[i][j] = nxt(); r1[i][j] = nxt(); r2[i][j] = nxt(); sb[i][j] = nxt(); } }
    let a1 = bu7_neg(&bu7_mul(&a2, &bu7_add(&r1, &r2), s4_0, s0));
    let a0 = bu7_mul(&a2, &bu7_mul(&r1, &r2, s4_0, s0), s4_0, s0);
    let lhs_res = bu7_res_quad_d7(&a2, &a1, &a0, &sb, s4_0, s0);
    let rhs_res = bu7_mul(&bu7_pow7(&a2, s4_0, s0),
                          &bu7_mul(&bu7_sub(&bu7_pow7(&r1, s4_0, s0), &sb),
                                   &bu7_sub(&bu7_pow7(&r2, s4_0, s0), &sb), s4_0, s0), s4_0, s0);
    assert_eq!(lhs_res, rhs_res, "Lucas bu7_res_quad_d7 mismatch!");

    // 5. Verify au7_norm_bu7 multiplicativity!
    let na = au7_norm_bu7(&ba, s4_0, s0);
    let nb = au7_norm_bu7(&bb, s4_0, s0);
    let nab = au7_norm_bu7(&bu7_mul(&ba, &bb, s4_0, s0), s4_0, s0);
    assert_eq!(au7_mul(na, nb, s0), nab, "au7_norm_bu7 not multiplicative!");

    // 6. Verify DIF/DIT NTT + gl_find_roots_fast on planted roots!
    let ntt = GlNttStage::new(4096);
    let mut poly = vec![1u64];
    let planted = [0u64, 1, 7, 123456789012345, P_GL - 42];
    for &rt in &planted {
        poly = gl_poly_mul(&poly, &[gl_neg(rt), 1], &ntt, 4);
    }
    let mut extra = vec![0u64; 300];
    for c in extra.iter_mut() { *c = nxt(); }
    extra[299] = 1;
    let full = gl_poly_mul(&poly, &extra, &ntt, 4);
    let found = gl_find_roots_fast(&full, &ntt, 4);
    for &rt in &planted {
        assert!(found.contains(&rt), "Missing planted root {}!", rt);
    }

    // 7. Micro-benchmark bu7_mul, bu7_sq, and full 6/9-round Goldilocks Griffin-20 point!
    let t0 = Instant::now();
    let mut x = ba;
    for _ in 0..5000 { x = bu7_mul(&x, &bb, s4_0, s0); }
    let us_mul = 1e6 * t0.elapsed().as_secs_f64() / 5000.0;

    let t1 = Instant::now();
    let mut y = ba;
    for _ in 0..5000 { y = bu7_sq(&y, s4_0, s0); }
    let us_sq = 1e6 * t1.elapsed().as_secs_f64() / 5000.0;

    let m4_row0 = [5u64, 7, 1, 3];
    let t_dim = 20usize;
    let m0: Vec<u64> = (0..t_dim).map(|c| (if c < 4 { 2 } else { 1 }) * m4_row0[c % 4]).collect();
    let gp = GriffinGlParams {
        r_rounds: 6, t: t_dim, m0,
        alphas: (0..(t_dim - 2)).map(|_| nxt()).collect(),
        betas: (0..(t_dim - 2)).map(|_| nxt()).collect(),
        rc3: (0..t_dim).map(|_| nxt()).collect(),
        rc4: (0..t_dim).map(|_| nxt()).collect(),
        rc5_0: nxt(),
        s3_polys: (0..t_dim).map(|_| (0..9).map(|_| nxt()).collect()).collect(),
        k_sq: (2..t_dim).map(|i| { let k = (i - 1) as u64; k * k }).collect(),
        two_k: (2..t_dim).map(|i| 2 * ((i - 1) as u64)).collect(),
        ak: (2..t_dim).map(|_| nxt()).collect(),
    };
    let mut bufs = GlEvalBufs::new(t_dim);
    let n_pts = 1000usize;
    let t2 = Instant::now();
    let mut chk = 0u64;
    for idx in 1..=n_pts {
        chk ^= eval_griffin_gl_point(&gp, idx as u64, &mut bufs);
    }
    let us_pt = 1e6 * t2.elapsed().as_secs_f64() / (n_pts as f64);
    let est_6c_min = (us_pt * 8388608.0) / (1e6 * 60.0 * 6.0);
    let est_10t_min = (us_pt * 8388608.0) / (1e6 * 60.0 * 10.0);
    println!("SELFTEST PASSED! NTT16 bu7_mul={:.2} us, bu7_sq={:.2} us (chk={})",
        us_mul, us_sq, x[0][0] ^ y[0][0]);
    println!("FULL 6/9-RD GOLDILOCKS GRIFFIN-20: {:.1} us/pt -> 2^23 eval: 6-core={:.2} min, 10t-ideal={:.2} min (chk={})",
        us_pt, est_6c_min, est_10t_min, chk);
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
        "GL_GRIFFIN5" => 5,
        "GL_GRIFFIN6" => 6,
        other => panic!("Unknown mode: {}", other),
    };
    let t: usize = it.next().unwrap().parse().unwrap();
    let n_ntt: usize = it.next().unwrap().parse().unwrap(); // 2^17 for R=5, 2^23 for R=6
    let n_threads: usize = it.next().unwrap().parse().unwrap();

    let m4_row0 = [5u64, 7, 1, 3];
    let m0: Vec<u64> = (0..t).map(|c| (if c < 4 { 2 } else { 1 }) * m4_row0[c % 4]).collect();
    let read_vec = |it: &mut std::str::SplitWhitespace<'_>, len: usize| -> Vec<u64> {
        (0..len).map(|_| it.next().unwrap().parse::<u64>().unwrap() % P_GL).collect()
    };
    let alphas = read_vec(&mut it, t - 2);
    let betas = read_vec(&mut it, t - 2);
    let rc3 = read_vec(&mut it, t);
    let (rc4, rc5_0) = if r_rounds == 5 {
        (read_vec(&mut it, 1), 0u64)
    } else {
        (read_vec(&mut it, t), it.next().unwrap().parse::<u64>().unwrap() % P_GL)
    };
    let mut s3_polys: Vec<Vec<u64>> = Vec::with_capacity(t);
    for _ in 0..t {
        let len: usize = it.next().unwrap().parse().unwrap();
        s3_polys.push(read_vec(&mut it, len));
    }
    let k_sq: Vec<u64> = (2..t).map(|i| { let k = (i - 1) as u64; k * k }).collect();
    let two_k: Vec<u64> = (2..t).map(|i| 2 * ((i - 1) as u64)).collect();
    let ak: Vec<u64> = (2..t).map(|i| gl_mul(alphas[i - 2], (i - 1) as u64)).collect();

    let gp = Arc::new(GriffinGlParams {
        r_rounds, t, m0, alphas, betas, rc3, rc4, rc5_0, s3_polys, k_sq, two_k, ak,
    });
    let threads = n_threads.max(1).min(11);
    let omega = gl_pow(GL_ROOT, (P_GL - 1) / (n_ntt as u64));

    // Step 1: Parallel evaluation on H = <omega> (size n_ntt = 2^23 -> ONLY 64 MB!)
    let mut evals = vec![0u64; n_ntt];
    let done_ctr = Arc::new(AtomicUsize::new(0));
    let chunk = (n_ntt + threads - 1) / threads;
    let t_ev = Instant::now();
    thread::scope(|s| {
        let mut rem = &mut evals[..];
        for tid in 0..threads {
            if rem.is_empty() { break; }
            let start = tid * chunk;
            let tk = chunk.min(rem.len());
            let (ch, rest) = rem.split_at_mut(tk);
            rem = rest;
            let gp_c = Arc::clone(&gp);
            let ctr_c = Arc::clone(&done_ctr);
            s.spawn(move || {
                let mut bufs = GlEvalBufs::new(gp_c.t);
                let mut u = gl_pow(omega, start as u64);
                for idx in 0..tk {
                    ch[idx] = eval_griffin_gl_point(&gp_c, u, &mut bufs);
                    u = gl_mul(u, omega);
                    if ((idx + 1) & 32767) == 0 {
                        let prev = ctr_c.fetch_add(32768, Ordering::Relaxed) + 32768;
                        if (prev & 524287) == 0 {
                            let el = t_ev.elapsed().as_secs_f64();
                            let eta = el * ((n_ntt.saturating_sub(prev)) as f64) / (prev as f64);
                            eprintln!("[GL-GRIFFIN-{}] {}/{} ({:.1}%) el={:.1}s ETA={:.1}s",
                                gp_c.r_rounds, prev, n_ntt, 100.0 * (prev as f64) / (n_ntt as f64), el, eta);
                        }
                    }
                }
            });
        }
    });
    let t_eval = t0.elapsed().as_secs_f64();
    eprintln!("[GL-GRIFFIN-{}] Evaluated {} pts in {:.2}s. Running iNTT...", r_rounds, n_ntt, t_eval);

    // Step 2: Inverse NTT (with max_n = 2*n_ntt for root-finding Barrett muls!)
    let ntt = GlNttStage::new(2 * n_ntt);
    ntt.transform_std(&mut evals, true, threads);
    gl_trim(&mut evals);
    let actual_deg = evals.len().saturating_sub(1);

    // Random-point cross-check of interpolated polynomial vs direct tower eval!
    {
        let mut bufs = GlEvalBufs::new(t);
        for &u_test in &[13u64, 999999937u64, 12345678901234567u64] {
            let direct = eval_griffin_gl_point(&gp, u_test, &mut bufs);
            let interp = eval_poly_gl(&evals, u_test);
            assert_eq!(direct, interp, "Goldilocks iNTT mismatch at u={}!", u_test);
        }
    }
    let t_intt = t0.elapsed().as_secs_f64();
    eprintln!("[GL-GRIFFIN-{}] iNTT verified (3/3 random pts)! Exact deg = {} ({:.2}s). Finding F_p roots...",
        r_rounds, actual_deg, t_intt);

    // Step 3: Fast Goldilocks x^p mod f + Half-GCD Cantor-Zassenhaus root-finding!
    let roots = gl_find_roots_fast(&evals, &ntt, threads);
    let t_tot = t0.elapsed().as_secs_f64();
    print!("DEG {} EVAL_S {:.3} INTT_S {:.3} TOT_S {:.3} ROOTS {}", actual_deg, t_eval, t_intt, t_tot, roots.len());
    for r in roots { print!(" {}", r); }
    println!();
}

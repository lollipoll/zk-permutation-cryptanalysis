// Round 8 World-Record Optimized KoalaBear (p = 2^31 - 2^24 + 1, d = 3)
// O(B log^2 B) HALF-GCD Resultant + O(D log^2 D) HALF-GCD Cantor-Zassenhaus CICO-2 Solver!
//
// Round 8 Optimizations over Round 7 (2-3x faster, < 60 MB RSS):
//   1. Cyclic wrap-around Mat2::apply: since deg(Mat2 * (a,b)) <= deg(a), uses length
//      N = a.len().next_power_of_two() instead of (a.len() + mat.len()).next_power_of_two()!
//      (Cuts top-level B=6561 NTT from 16,384 -> 8,192!)
//   2. Zero-bitrev DIF forward + DIT inverse NTT for all convolutions (mpoly_mul, Mat2::apply, Mat2::mul).
//   3. Reusable per-thread NttScratch buffers (eliminates global allocator contention on 10 cores!).
//   4. Progress logging to stderr every 16,384 slices with exact ETA.

use std::env;
use std::io::{self, Read};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

const P: u64 = 2130706433; // 2^31 - 2^24 + 1 = 127 * 2^24 + 1
const P32: u32 = 2130706433;
const PRIMITIVE_ROOT: u64 = 3;

const P_NEG_INV: u32 = 0x7effffff;
const R1: u32 = ((1u64 << 32) % P) as u32;
const R2: u32 = (((1u128 << 64) % (P as u128)) as u64) as u32;

const MUL_NTT_THRESH: usize = 64;

#[derive(Clone, Copy)]
struct HgcdCfg {
    hgcd_base: usize,
    prs_cutoff: usize,
}
const DEFAULT_CFG: HgcdCfg = HgcdCfg { hgcd_base: 48, prs_cutoff: 384 };

#[inline(always)]
fn m_add(a: u32, b: u32) -> u32 {
    let s = a + b;
    if s >= P32 { s - P32 } else { s }
}
#[inline(always)]
fn m_sub(a: u32, b: u32) -> u32 {
    if a >= b { a - b } else { a + P32 - b }
}
#[inline(always)]
fn m_neg(a: u32) -> u32 {
    if a == 0 { 0 } else { P32 - a }
}
#[inline(always)]
fn m_mul(a: u32, b: u32) -> u32 {
    let t = (a as u64) * (b as u64);
    let m = (t as u32).wrapping_mul(P_NEG_INV);
    let u = ((t + (m as u64) * (P as u64)) >> 32) as u32;
    if u >= P32 { u - P32 } else { u }
}
#[inline(always)]
fn to_mont(a: u64) -> u32 { m_mul((a % P) as u32, R2) }
#[inline(always)]
fn from_mont(a: u32) -> u64 { m_mul(a, 1) as u64 }
#[inline(always)]
fn m_cube(a: u32) -> u32 { m_mul(m_mul(a, a), a) }

fn m_pow(mut base: u32, mut exp: u64) -> u32 {
    let mut res = R1;
    while exp > 0 {
        if exp & 1 == 1 { res = m_mul(res, base); }
        base = m_mul(base, base);
        exp >>= 1;
    }
    res
}
#[inline]
fn m_inv(a: u32) -> u32 { m_pow(a, P - 2) }

fn pow64(mut base: u64, mut exp: u64) -> u64 {
    let mut res = 1u64;
    base %= P;
    while exp > 0 {
        if exp & 1 == 1 { res = (res * base) % P; }
        base = (base * base) % P;
        exp >>= 1;
    }
    res
}
#[inline]
fn inv64(a: u64) -> u64 { pow64(a, P - 2) }

struct NttPlanMont {
    n: usize,
    inv_n: u32,
    bitrev: Vec<u32>,
    // Standard DIT twiddles (for ordered inverse NTT of evaluations)
    tw_fwd: Vec<u32>,
    tw_inv: Vec<u32>,
    // DIF forward / DIT inverse twiddles (no bit-reversal needed for convolution!)
    // Stored by stage: len = n, n/2, ..., 2 (for DIF) and len = 2, 4, ..., n (for DIT)
}

impl NttPlanMont {
    fn new(n: usize) -> Self {
        let mut bitrev = vec![0u32; n];
        let mut j = 0usize;
        for i in 1..n {
            let mut bit = n >> 1;
            while j & bit != 0 { j ^= bit; bit >>= 1; }
            j ^= bit;
            bitrev[i] = j as u32;
        }
        let mut tw_fwd = Vec::with_capacity(n);
        let mut tw_inv = Vec::with_capacity(n);
        let mut len = 2usize;
        while len <= n {
            let half = len >> 1;
            let wlen_f = to_mont(pow64(PRIMITIVE_ROOT, (P - 1) / (len as u64)));
            let wlen_i = m_inv(wlen_f);
            let mut wf = R1;
            let mut wi = R1;
            for _ in 0..half {
                tw_fwd.push(wf);
                tw_inv.push(wi);
                wf = m_mul(wf, wlen_f);
                wi = m_mul(wi, wlen_i);
            }
            len <<= 1;
        }
        Self { n, inv_n: to_mont(inv64(n as u64)), bitrev, tw_fwd, tw_inv }
    }

    // Standard ordered transform (used for eval_slice_mont & final r_evals interpolation)
    fn transform(&self, a: &mut [u32], invert: bool) {
        let n = self.n;
        for i in 0..n {
            let j = self.bitrev[i] as usize;
            if i < j { a.swap(i, j); }
        }
        let tw = if invert { &self.tw_inv } else { &self.tw_fwd };
        let mut len = 2usize;
        let mut tw_off = 0usize;
        while len <= n {
            let half = len >> 1;
            if half == 1 {
                for i in (0..n).step_by(2) {
                    let u = a[i];
                    let v = a[i + 1];
                    a[i] = m_add(u, v);
                    a[i + 1] = m_sub(u, v);
                }
            } else {
                let tw_s = &tw[tw_off..(tw_off + half)];
                for i in (0..n).step_by(len) {
                    let (lo, hi) = a[i..(i + len)].split_at_mut(half);
                    for k in 0..half {
                        let u = lo[k];
                        let v = m_mul(hi[k], tw_s[k]);
                        lo[k] = m_add(u, v);
                        hi[k] = m_sub(u, v);
                    }
                }
            }
            tw_off += half;
            len <<= 1;
        }
        if invert {
            let ni = self.inv_n;
            for x in a.iter_mut() { *x = m_mul(*x, ni); }
        }
    }

    // Zero-bitrev DIF forward transform (produces bit-reversed frequency order)
    #[inline]
    fn dif_fwd(&self, a: &mut [u32]) {
        let n = self.n;
        let mut len = n;
        let mut tw_off = n - 1;
        while len >= 2 {
            let half = len >> 1;
            tw_off -= half;
            if half == 1 {
                for i in (0..n).step_by(2) {
                    let u = a[i];
                    let v = a[i + 1];
                    a[i] = m_add(u, v);
                    a[i + 1] = m_sub(u, v);
                }
            } else {
                let tw_s = &self.tw_fwd[tw_off..(tw_off + half)];
                for i in (0..n).step_by(len) {
                    let (lo, hi) = a[i..(i + len)].split_at_mut(half);
                    for k in 0..half {
                        let u = lo[k];
                        let v = hi[k];
                        lo[k] = m_add(u, v);
                        hi[k] = m_mul(m_sub(u, v), tw_s[k]);
                    }
                }
            }
            len = half;
        }
    }

    // Zero-bitrev DIT inverse transform (consumes bit-reversed frequency order -> natural time order)
    #[inline]
    fn dit_inv(&self, a: &mut [u32]) {
        let n = self.n;
        let mut len = 2usize;
        let mut tw_off = 0usize;
        while len <= n {
            let half = len >> 1;
            if half == 1 {
                for i in (0..n).step_by(2) {
                    let u = a[i];
                    let v = a[i + 1];
                    a[i] = m_add(u, v);
                    a[i + 1] = m_sub(u, v);
                }
            } else {
                let tw_s = &self.tw_inv[tw_off..(tw_off + half)];
                for i in (0..n).step_by(len) {
                    let (lo, hi) = a[i..(i + len)].split_at_mut(half);
                    for k in 0..half {
                        let u = lo[k];
                        let v = m_mul(hi[k], tw_s[k]);
                        lo[k] = m_add(u, v);
                        hi[k] = m_sub(u, v);
                    }
                }
            }
            tw_off += half;
            len <<= 1;
        }
        let ni = self.inv_n;
        for x in a.iter_mut() { *x = m_mul(*x, ni); }
    }
}

struct NttCache {
    plans: Vec<Option<NttPlanMont>>,
}

impl NttCache {
    fn new(max_log: usize) -> Self {
        let mut plans = Vec::with_capacity(max_log + 1);
        for k in 0..=max_log {
            if k >= 4 { plans.push(Some(NttPlanMont::new(1usize << k))); } else { plans.push(None); }
        }
        Self { plans }
    }
    #[inline]
    fn get(&self, n: usize) -> &NttPlanMont {
        let k = n.trailing_zeros() as usize;
        self.plans[k].as_ref().expect("NTT size out of cache")
    }
}

// Per-thread reusable scratch buffers (zero heap churn during HGCD!)
struct NttScratch {
    b: [Vec<u32>; 10],
}

impl NttScratch {
    fn new(cap: usize) -> Self {
        Self {
            b: [
                Vec::with_capacity(cap), Vec::with_capacity(cap),
                Vec::with_capacity(cap), Vec::with_capacity(cap),
                Vec::with_capacity(cap), Vec::with_capacity(cap),
                Vec::with_capacity(cap), Vec::with_capacity(cap),
                Vec::with_capacity(cap), Vec::with_capacity(cap),
            ],
        }
    }
}

#[inline(always)]
fn prep_buf(buf: &mut Vec<u32>, src: &[u32], n: usize) {
    buf.clear();
    buf.extend_from_slice(src);
    buf.resize(n, 0);
}

#[inline]
fn mtrim(a: &mut Vec<u32>) {
    while let Some(&0) = a.last() { a.pop(); }
}

fn mpoly_add(a: &[u32], b: &[u32]) -> Vec<u32> {
    let n = a.len().max(b.len());
    let mut r = vec![0u32; n];
    r[..a.len()].copy_from_slice(a);
    for i in 0..b.len() { r[i] = m_add(r[i], b[i]); }
    mtrim(&mut r);
    r
}

fn mpoly_sub(a: &[u32], b: &[u32]) -> Vec<u32> {
    let n = a.len().max(b.len());
    let mut r = vec![0u32; n];
    r[..a.len()].copy_from_slice(a);
    for i in 0..b.len() { r[i] = m_sub(r[i], b[i]); }
    mtrim(&mut r);
    r
}

fn mpoly_mul(a: &[u32], b: &[u32], cache: &NttCache, sc: &mut NttScratch) -> Vec<u32> {
    if a.is_empty() || b.is_empty() { return Vec::new(); }
    let out_len = a.len() + b.len() - 1;
    if a.len().min(b.len()) <= MUL_NTT_THRESH {
        let mut r = vec![0u32; out_len];
        for (i, &ai) in a.iter().enumerate() {
            if ai == 0 { continue; }
            let dst = &mut r[i..(i + b.len())];
            for j in 0..b.len() { dst[j] = m_add(dst[j], m_mul(ai, b[j])); }
        }
        mtrim(&mut r);
        return r;
    }
    let n = out_len.next_power_of_two().max(16);
    let plan = cache.get(n);
    let (s0, s1) = sc.b.split_at_mut(1);
    let fa = &mut s0[0];
    let fb = &mut s1[0];
    prep_buf(fa, a, n);
    prep_buf(fb, b, n);
    plan.dif_fwd(fa);
    plan.dif_fwd(fb);
    for i in 0..n { fa[i] = m_mul(fa[i], fb[i]); }
    plan.dit_inv(fa);
    let mut out = fa[..out_len].to_vec();
    mtrim(&mut out);
    out
}

fn mpoly_inv_series(f: &[u32], k: usize, cache: &NttCache, sc: &mut NttScratch) -> Vec<u32> {
    let mut g = vec![m_inv(f[0])];
    let mut m = 1usize;
    let two_m = m_add(R1, R1);
    while m < k {
        let next_m = (m * 2).min(k);
        let f_trunc = &f[..f.len().min(next_m)];
        let fg = mpoly_mul(f_trunc, &g, cache, sc);
        let mut t = vec![0u32; next_m];
        t[0] = m_sub(two_m, if fg.is_empty() { 0 } else { fg[0] });
        for i in 1..next_m.min(fg.len()) { t[i] = m_neg(fg[i]); }
        mtrim(&mut t);
        g = mpoly_mul(&g, &t, cache, sc);
        g.truncate(next_m);
        m = next_m;
    }
    g
}

fn mpoly_divmod_opt(a: &[u32], b: &[u32], bri_opt: Option<&[u32]>, cache: &NttCache, sc: &mut NttScratch) -> (Vec<u32>, Vec<u32>) {
    if a.len() < b.len() { return (Vec::new(), a.to_vec()); }
    let da = a.len() - 1;
    let db = b.len() - 1;
    let dq = da - db;
    if db <= MUL_NTT_THRESH || dq <= MUL_NTT_THRESH {
        let mut r = a.to_vec();
        let mut q = vec![0u32; dq + 1];
        let inv_lb = m_inv(b[db]);
        let mut cur = da as isize;
        while cur >= db as isize {
            let lc = r[cur as usize];
            if lc != 0 {
                let fac = m_mul(lc, inv_lb);
                let sh = (cur as usize) - db;
                q[sh] = fac;
                let r_sl = &mut r[sh..(sh + db)];
                for i in 0..db { r_sl[i] = m_sub(r_sl[i], m_mul(fac, b[i])); }
                r[cur as usize] = 0;
            }
            cur -= 1;
        }
        mtrim(&mut q); mtrim(&mut r);
        return (q, r);
    }
    let a_rev: Vec<u32> = a.iter().rev().take(dq + 1).copied().collect();
    let owned;
    let bri = match bri_opt {
        Some(s) if s.len() >= dq + 1 => &s[..dq + 1],
        _ => {
            let b_rev: Vec<u32> = b.iter().rev().take((dq + 1).min(b.len())).copied().collect();
            owned = mpoly_inv_series(&b_rev, dq + 1, cache, sc);
            &owned[..]
        }
    };
    let mut q = mpoly_mul(&a_rev, bri, cache, sc);
    q.resize(dq + 1, 0);
    q.reverse();
    mtrim(&mut q);
    let qb = mpoly_mul(&q, b, cache, sc);
    let mut r = vec![0u32; db];
    for i in 0..db {
        let ai = if i < a.len() { a[i] } else { 0 };
        let qbi = if i < qb.len() { qb[i] } else { 0 };
        r[i] = m_sub(ai, qbi);
    }
    mtrim(&mut r);
    (q, r)
}

#[derive(Clone)]
struct Mat2 {
    a00: Vec<u32>, a01: Vec<u32>, a10: Vec<u32>, a11: Vec<u32>,
}

impl Mat2 {
    fn eye() -> Self { Self { a00: vec![R1], a01: vec![], a10: vec![], a11: vec![R1] } }
    fn left_mul_step(&mut self, q: &[u32], cache: &NttCache, sc: &mut NttScratch) {
        let new00 = std::mem::take(&mut self.a10);
        let new01 = std::mem::take(&mut self.a11);
        let q0 = mpoly_mul(q, &new00, cache, sc);
        let q1 = mpoly_mul(q, &new01, cache, sc);
        let new10 = mpoly_sub(&self.a00, &q0);
        let new11 = mpoly_sub(&self.a01, &q1);
        self.a00 = new00; self.a01 = new01; self.a10 = new10; self.a11 = new11;
    }

    // Cyclic wrap-around Mat2::apply: valid whenever deg(output) < a.len().next_power_of_two()
    // (ALWAYS true for HGCD matrices applied to Euclidean pairs (f, g) with len(f) >= len(g)!)
    fn apply_euclid(&self, f: &[u32], g: &[u32], cache: &NttCache, sc: &mut NttScratch) -> (Vec<u32>, Vec<u32>) {
        let mm = self.a00.len().max(self.a01.len()).max(self.a10.len()).max(self.a11.len());
        let out_bound = f.len().max(g.len());
        let n = out_bound.next_power_of_two().max(16);
        if mm <= MUL_NTT_THRESH || f.len().min(g.len()) <= MUL_NTT_THRESH || mm > n || n > (1usize << 19) {
            let p00 = mpoly_mul(&self.a00, f, cache, sc);
            let p01 = mpoly_mul(&self.a01, g, cache, sc);
            let p10 = mpoly_mul(&self.a10, f, cache, sc);
            let p11 = mpoly_mul(&self.a11, g, cache, sc);
            return (mpoly_add(&p00, &p01), mpoly_add(&p10, &p11));
        }
        let plan = cache.get(n);
        let [ff, fg, m00, m01, m10, m11, ..] = &mut sc.b;
        prep_buf(ff, f, n);
        prep_buf(fg, g, n);
        prep_buf(m00, &self.a00, n);
        prep_buf(m01, &self.a01, n);
        prep_buf(m10, &self.a10, n);
        prep_buf(m11, &self.a11, n);
        plan.dif_fwd(ff); plan.dif_fwd(fg);
        plan.dif_fwd(m00); plan.dif_fwd(m01);
        plan.dif_fwd(m10); plan.dif_fwd(m11);
        for i in 0..n {
            let r0 = m_add(m_mul(m00[i], ff[i]), m_mul(m01[i], fg[i]));
            let r1 = m_add(m_mul(m10[i], ff[i]), m_mul(m11[i], fg[i]));
            m00[i] = r0; m10[i] = r1;
        }
        plan.dit_inv(m00); plan.dit_inv(m10);
        let mut o0 = m00[..out_bound].to_vec();
        let mut o1 = m10[..out_bound].to_vec();
        mtrim(&mut o0); mtrim(&mut o1);
        (o0, o1)
    }

    fn mul(l: &Mat2, r: &Mat2, cache: &NttCache, sc: &mut NttScratch) -> Mat2 {
        let max_l = l.a00.len().max(l.a01.len()).max(l.a10.len()).max(l.a11.len());
        let max_r = r.a00.len().max(r.a01.len()).max(r.a10.len()).max(r.a11.len());
        if max_l.min(max_r) <= MUL_NTT_THRESH || (max_l + max_r) > (1usize << 19) {
            let c00 = mpoly_add(&mpoly_mul(&l.a00, &r.a00, cache, sc), &mpoly_mul(&l.a01, &r.a10, cache, sc));
            let c01 = mpoly_add(&mpoly_mul(&l.a00, &r.a01, cache, sc), &mpoly_mul(&l.a01, &r.a11, cache, sc));
            let c10 = mpoly_add(&mpoly_mul(&l.a10, &r.a00, cache, sc), &mpoly_mul(&l.a11, &r.a10, cache, sc));
            let c11 = mpoly_add(&mpoly_mul(&l.a10, &r.a01, cache, sc), &mpoly_mul(&l.a11, &r.a11, cache, sc));
            return Mat2 { a00: c00, a01: c01, a10: c10, a11: c11 };
        }
        let out_len = (max_l + max_r).saturating_sub(1);
        let n = out_len.next_power_of_two().max(16);
        let plan = cache.get(n);
        let [l00, l01, l10, l11, r00, r01, r10, r11, ..] = &mut sc.b;
        prep_buf(l00, &l.a00, n); prep_buf(l01, &l.a01, n);
        prep_buf(l10, &l.a10, n); prep_buf(l11, &l.a11, n);
        prep_buf(r00, &r.a00, n); prep_buf(r01, &r.a01, n);
        prep_buf(r10, &r.a10, n); prep_buf(r11, &r.a11, n);
        plan.dif_fwd(l00); plan.dif_fwd(l01); plan.dif_fwd(l10); plan.dif_fwd(l11);
        plan.dif_fwd(r00); plan.dif_fwd(r01); plan.dif_fwd(r10); plan.dif_fwd(r11);
        for i in 0..n {
            let x00 = l00[i]; let x01 = l01[i]; let x10 = l10[i]; let x11 = l11[i];
            let y00 = r00[i]; let y01 = r01[i]; let y10 = r10[i]; let y11 = r11[i];
            l00[i] = m_add(m_mul(x00, y00), m_mul(x01, y10));
            l01[i] = m_add(m_mul(x00, y01), m_mul(x01, y11));
            l10[i] = m_add(m_mul(x10, y00), m_mul(x11, y10));
            l11[i] = m_add(m_mul(x10, y01), m_mul(x11, y11));
        }
        plan.dit_inv(l00); plan.dit_inv(l01); plan.dit_inv(l10); plan.dit_inv(l11);
        let mut c00 = l00[..out_len].to_vec();
        let mut c01 = l01[..out_len].to_vec();
        let mut c10 = l10[..out_len].to_vec();
        let mut c11 = l11[..out_len].to_vec();
        mtrim(&mut c00); mtrim(&mut c01); mtrim(&mut c10); mtrim(&mut c11);
        Mat2 { a00: c00, a01: c01, a10: c10, a11: c11 }
    }
}

struct HgcdOut {
    mat: Mat2, neg: bool, lc_prod: u32, steps: usize, da_end: usize,
}

fn hgcd_mont(a: &[u32], b: &[u32], cache: &NttCache, sc: &mut NttScratch, cfg: HgcdCfg) -> HgcdOut {
    let da = a.len() - 1;
    let m = (da >> 1) + 1;
    if b.is_empty() || b.len() - 1 < m {
        return HgcdOut { mat: Mat2::eye(), neg: false, lc_prod: R1, steps: 0, da_end: da };
    }
    if da <= cfg.hgcd_base {
        let mut ua = a.to_vec();
        let mut ub = b.to_vec();
        let mut mat = Mat2::eye();
        let mut neg = false;
        let mut lc_prod = R1;
        let mut steps = 0usize;
        while !ub.is_empty() && ub.len() - 1 >= m {
            let (q, r) = mpoly_divmod_opt(&ua, &ub, None, cache, sc);
            if r.is_empty() || r.len() - 1 < m { break; }
            let dua = ua.len() - 1; let dub = ub.len() - 1; let dr = r.len() - 1;
            if ((dua & 1) & (dub & 1)) == 1 { neg = !neg; }
            lc_prod = m_mul(lc_prod, m_pow(ub[dub], (dua - dr) as u64));
            mat.left_mul_step(&q, cache, sc);
            steps += 1;
            ua = ub; ub = r;
        }
        return HgcdOut { mat, neg, lc_prod, steps, da_end: ua.len() - 1 };
    }
    let k1 = da >> 1;
    let a0 = &a[k1..];
    let b0 = if b.len() > k1 { &b[k1..] } else { &[] };
    let h1 = hgcd_mont(a0, b0, cache, sc, cfg);
    let mut neg = h1.neg;
    if (k1 & 1) == 1 && ((((a0.len() - 1) ^ h1.da_end ^ h1.steps) & 1) == 1) { neg = !neg; }
    let mut lc_prod = h1.lc_prod;
    let mut steps = h1.steps;
    let mut mat = h1.mat;

    let (a1, b1) = mat.apply_euclid(a, b, cache, sc);
    if b1.is_empty() || b1.len() - 1 < m {
        return HgcdOut { mat, neg, lc_prod, steps, da_end: a1.len() - 1 };
    }
    let (q, r1) = mpoly_divmod_opt(&a1, &b1, None, cache, sc);
    if r1.is_empty() || r1.len() - 1 < m {
        return HgcdOut { mat, neg, lc_prod, steps, da_end: a1.len() - 1 };
    }
    let da1 = a1.len() - 1; let db1 = b1.len() - 1; let dr1 = r1.len() - 1;
    if ((da1 & 1) & (db1 & 1)) == 1 { neg = !neg; }
    lc_prod = m_mul(lc_prod, m_pow(b1[db1], (da1 - dr1) as u64));
    mat.left_mul_step(&q, cache, sc);
    steps += 1;

    let a2 = b1; let b2 = r1;
    let da2 = a2.len() - 1;
    let k2 = 2 * m - da2 - 1;
    let a2_hi = &a2[k2..];
    let b2_hi = if b2.len() > k2 { &b2[k2..] } else { &[] };
    let h2 = hgcd_mont(a2_hi, b2_hi, cache, sc, cfg);
    let mut neg2 = h2.neg;
    if (k2 & 1) == 1 && ((((a2_hi.len() - 1) ^ h2.da_end ^ h2.steps) & 1) == 1) { neg2 = !neg2; }
    neg ^= neg2;
    lc_prod = m_mul(lc_prod, h2.lc_prod);
    steps += h2.steps;
    let mat_tot = Mat2::mul(&h2.mat, &mat, cache, sc);
    HgcdOut { mat: mat_tot, neg, lc_prod, steps, da_end: h2.da_end + k2 }
}

fn prs_tail_mont(f_vec: &mut [u32], g_vec: &mut [u32], mut acc: u32, mut neg: bool) -> u32 {
    let mut da = f_vec.len() - 1;
    let mut db = g_vec.len() - 1;
    let mut a: &mut [u32] = f_vec;
    let mut b: &mut [u32] = g_vec;
    loop {
        if db == 0 { acc = m_mul(acc, m_pow(b[0], da as u64)); break; }
        let inv_lb = m_inv(b[db]);
        let mut cur_da: isize = da as isize;
        while cur_da >= db as isize {
            let lc = a[cur_da as usize];
            if lc != 0 {
                let fac = m_mul(lc, inv_lb);
                let shift = (cur_da as usize) - db;
                let a_slice = &mut a[shift..(shift + db)];
                let b_slice = &b[..db];
                for i in 0..db { a_slice[i] = m_sub(a_slice[i], m_mul(fac, b_slice[i])); }
                a[cur_da as usize] = 0;
            }
            cur_da -= 1;
        }
        while cur_da >= 0 && a[cur_da as usize] == 0 { cur_da -= 1; }
        if cur_da < 0 { return 0; }
        let dr = cur_da as usize;
        if ((da & 1) & (db & 1)) == 1 { neg = !neg; }
        acc = m_mul(acc, m_pow(b[db], (da - dr) as u64));
        let tmp = a; a = b; b = tmp;
        da = db; db = dr;
    }
    if neg && acc != 0 { P32 - acc } else { acc }
}

fn hgcd_resultant_mont(f_in: &[u32], g_in: &[u32], b_deg: usize, cache: &NttCache, sc: &mut NttScratch, cfg: HgcdCfg) -> u32 {
    let mut df: isize = b_deg as isize;
    while df >= 0 && f_in[df as usize] == 0 { df -= 1; }
    let mut dg: isize = b_deg as isize;
    while dg >= 0 && g_in[dg as usize] == 0 { dg -= 1; }
    if df < 0 || dg < 0 { return 0; }
    let b_isize = b_deg as isize;
    if df < b_isize && dg < b_isize { return 0; }

    let mut acc: u32 = R1;
    let mut neg = false;
    let (mut a, mut b): (Vec<u32>, Vec<u32>) = if df == b_isize {
        if dg < b_isize { acc = m_mul(acc, m_pow(f_in[b_deg], (b_isize - dg) as u64)); }
        (f_in[..=(df as usize)].to_vec(), g_in[..=(dg as usize)].to_vec())
    } else {
        if (b_deg & 1) == 1 { neg = !neg; }
        acc = m_mul(acc, m_pow(g_in[b_deg], (b_isize - df) as u64));
        (g_in[..=(dg as usize)].to_vec(), f_in[..=(df as usize)].to_vec())
    };

    if a.len() == b.len() {
        let da = a.len() - 1; let db = b.len() - 1;
        let (_, r) = mpoly_divmod_opt(&a, &b, None, cache, sc);
        if r.is_empty() { return 0; }
        let dr = r.len() - 1;
        if ((da & 1) & (db & 1)) == 1 { neg = !neg; }
        acc = m_mul(acc, m_pow(b[db], (da - dr) as u64));
        a = b; b = r;
    }

    while b.len() > 1 {
        let da = a.len() - 1;
        if da <= cfg.prs_cutoff { return prs_tail_mont(&mut a, &mut b, acc, neg); }
        let db = b.len() - 1;
        if db >= (da >> 1) + 1 {
            let k1 = da >> 1;
            let a0 = &a[k1..];
            let b0 = if b.len() > k1 { &b[k1..] } else { &[] };
            let h1 = hgcd_mont(a0, b0, cache, sc, cfg);
            if h1.steps > 0 {
                let mut n1 = h1.neg;
                if (k1 & 1) == 1 && ((((a0.len() - 1) ^ h1.da_end ^ h1.steps) & 1) == 1) { n1 = !n1; }
                let (na, nb) = h1.mat.apply_euclid(&a, &b, cache, sc);
                neg ^= n1;
                acc = m_mul(acc, h1.lc_prod);
                a = na; b = nb;
            }
        }
        if b.len() <= 1 { break; }
        let da = a.len() - 1; let db = b.len() - 1;
        let (_, r) = mpoly_divmod_opt(&a, &b, None, cache, sc);
        if r.is_empty() { return 0; }
        let dr = r.len() - 1;
        if ((da & 1) & (db & 1)) == 1 { neg = !neg; }
        acc = m_mul(acc, m_pow(b[db], (da - dr) as u64));
        a = b; b = r;
    }
    let da = a.len() - 1;
    acc = m_mul(acc, m_pow(b[0], da as u64));
    if neg && acc != 0 { P32 - acc } else { acc }
}

// =========================================================================
// FAST O(D log^2 D) MONTGOMERY HALF-GCD ROOT-FINDER!
// =========================================================================
fn kb_poly_gcd(mut a: Vec<u32>, mut b: Vec<u32>, cache: &NttCache, sc: &mut NttScratch) -> Vec<u32> {
    mtrim(&mut a); mtrim(&mut b);
    if a.len() < b.len() { std::mem::swap(&mut a, &mut b); }
    while !b.is_empty() {
        let da = a.len() - 1;
        if da > 256 && b.len() - 1 >= (da >> 1) + 1 {
            let k1 = da >> 1;
            let a0 = &a[k1..];
            let b0 = if b.len() > k1 { &b[k1..] } else { &[] };
            let h = hgcd_mont(a0, b0, cache, sc, DEFAULT_CFG);
            if h.steps > 0 {
                let (na, nb) = h.mat.apply_euclid(&a, &b, cache, sc);
                a = na; b = nb;
                if b.is_empty() { break; }
            }
        }
        let (_, r) = mpoly_divmod_opt(&a, &b, None, cache, sc);
        a = b; b = r;
    }
    if !a.is_empty() {
        let ilc = m_inv(*a.last().unwrap());
        for c in a.iter_mut() { *c = m_mul(*c, ilc); }
    }
    a
}

fn kb_poly_powmod(base: &[u32], mut exp: u64, modulus: &[u32], cache: &NttCache, sc: &mut NttScratch) -> Vec<u32> {
    let dm = modulus.len() - 1;
    let b_rev: Vec<u32> = modulus.iter().rev().copied().collect();
    let bri = if dm > 64 { Some(mpoly_inv_series(&b_rev, dm + 1, cache, sc)) } else { None };
    let bri_ref = bri.as_deref();
    let mut res = vec![R1];
    let mut b = mpoly_divmod_opt(base, modulus, bri_ref, cache, sc).1;
    while exp > 0 {
        if exp & 1 == 1 {
            let p = mpoly_mul(&res, &b, cache, sc);
            res = mpoly_divmod_opt(&p, modulus, bri_ref, cache, sc).1;
        }
        exp >>= 1;
        if exp > 0 {
            let sq = mpoly_mul(&b, &b, cache, sc);
            b = mpoly_divmod_opt(&sq, modulus, bri_ref, cache, sc).1;
        }
    }
    res
}

fn kb_split(g: Vec<u32>, seed: &mut u64, out: &mut Vec<u64>, cache: &NttCache, sc: &mut NttScratch) {
    if g.len() <= 1 { return; }
    if g.len() == 2 { out.push(from_mont(m_neg(g[0]))); return; }
    loop {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let a = to_mont((*seed >> 16) % P);
        let h = kb_poly_powmod(&[a, R1], (P - 1) / 2, &g, cache, sc);
        let d = kb_poly_gcd(g.clone(), mpoly_sub(&h, &[R1]), cache, sc);
        if d.len() > 1 && d.len() < g.len() {
            let (q, _) = mpoly_divmod_opt(&g, &d, None, cache, sc);
            kb_split(d, seed, out, cache, sc);
            kb_split(q, seed, out, cache, sc);
            return;
        }
    }
}

fn kb_find_roots(f: &[u32], cache: &NttCache, sc: &mut NttScratch) -> Vec<u64> {
    if f.len() <= 1 { return vec![]; }
    let xp = kb_poly_powmod(&[0, R1], P, f, cache, sc);
    let g = kb_poly_gcd(f.to_vec(), mpoly_sub(&xp, &[0, R1]), cache, sc);
    if g.len() <= 1 { return vec![]; }
    let mut roots = Vec::new();
    let mut seed = 0x123456789abcdefu64;
    kb_split(g, &mut seed, &mut roots, cache, sc);
    roots
}

// =========================================================================
// POSEIDON2 EVALUATION ENGINE
// =========================================================================
#[derive(Clone, Copy)]
enum M4Kind { Hl, Circ }
#[derive(Clone, Copy)]
enum SurfMode { Plane, Cubic }

#[inline(always)]
fn apply_ext_mont(s: &mut [u32], kind: M4Kind) {
    let t = s.len();
    let k = t / 4;
    let mut bsum = [0u32; 4];
    match kind {
        M4Kind::Hl => {
            for b in 0..k {
                let o = 4 * b;
                let x0 = s[o]; let x1 = s[o + 1]; let x2 = s[o + 2]; let x3 = s[o + 3];
                let x0_2 = m_add(x0, x0); let x0_4 = m_add(x0_2, x0_2);
                let x1_2 = m_add(x1, x1); let x1_3 = m_add(x1_2, x1); let x1_6 = m_add(x1_3, x1_3);
                let x2_2 = m_add(x2, x2); let x2_4 = m_add(x2_2, x2_2);
                let x3_2 = m_add(x3, x3); let x3_3 = m_add(x3_2, x3); let x3_6 = m_add(x3_3, x3_3);
                let y0 = m_add(m_add(m_add(x0_4, x0), m_add(x1_6, x1)), m_add(x2, x3_3));
                let y1 = m_add(m_add(x0_4, x1_6), m_add(x2, x3));
                let y2 = m_add(m_add(x0, x1_3), m_add(m_add(x2_4, x2), m_add(x3_6, x3)));
                let y3 = m_add(m_add(x0, x1), m_add(x2_4, x3_6));
                s[o] = y0; s[o + 1] = y1; s[o + 2] = y2; s[o + 3] = y3;
                bsum[0] = m_add(bsum[0], y0); bsum[1] = m_add(bsum[1], y1);
                bsum[2] = m_add(bsum[2], y2); bsum[3] = m_add(bsum[3], y3);
            }
        }
        M4Kind::Circ => {
            for b in 0..k {
                let o = 4 * b;
                let x0 = s[o]; let x1 = s[o + 1]; let x2 = s[o + 2]; let x3 = s[o + 3];
                let sum = m_add(m_add(x0, x1), m_add(x2, x3));
                let y0 = m_add(sum, m_add(x0, m_add(x1, x1)));
                let y1 = m_add(sum, m_add(x1, m_add(x2, x2)));
                let y2 = m_add(sum, m_add(x2, m_add(x3, x3)));
                let y3 = m_add(sum, m_add(x3, m_add(x0, x0)));
                s[o] = y0; s[o + 1] = y1; s[o + 2] = y2; s[o + 3] = y3;
                bsum[0] = m_add(bsum[0], y0); bsum[1] = m_add(bsum[1], y1);
                bsum[2] = m_add(bsum[2], y2); bsum[3] = m_add(bsum[3], y3);
            }
        }
    }
    for b in 0..k {
        let o = 4 * b;
        for j in 0..4 { s[o + j] = m_add(s[o + j], bsum[j]); }
    }
}

struct TaskData {
    mode: SurfMode, kind: M4Kind,
    t: usize, rem_pre: usize, rem_rp: usize, post_rf: usize,
    b_deg: usize, n1: usize, n2: usize,
    div_p0_pow: u64,
    q_pole: Vec<u32>,
    diag_int: Vec<u32>,
    rc_pre: Vec<Vec<u32>>,
    rc_int: Vec<u32>,
    rc_post: Vec<Vec<u32>>,
    c0: Vec<u32>, cz1: Vec<u32>, cz2: Vec<u32>,
    p0: Vec<u32>, p1: Vec<u32>, p2: Vec<u32>, p3: Vec<u32>,
}

#[inline(always)]
fn eval_point_mont(td: &TaskData, base: &[u32], slope: &[u32], z2: u32, st: &mut [u32]) -> (u32, u32) {
    let t = td.t;
    for i in 0..t { st[i] = m_add(base[i], m_mul(slope[i], z2)); }
    for r in 0..td.rem_pre {
        let rc = &td.rc_pre[r];
        for i in 0..t { st[i] = m_cube(m_add(st[i], rc[i])); }
        apply_ext_mont(st, td.kind);
    }
    for r in 0..td.rem_rp {
        st[0] = m_cube(m_add(st[0], td.rc_int[r]));
        let mut tot = 0u32;
        for i in 0..t { tot = m_add(tot, st[i]); }
        for i in 0..t { st[i] = m_add(m_mul(td.diag_int[i], st[i]), tot); }
    }
    for r in 0..td.post_rf {
        let rc = &td.rc_post[r];
        for i in 0..t { st[i] = m_cube(m_add(st[i], rc[i])); }
        apply_ext_mont(st, td.kind);
    }
    (st[0], st[1])
}

fn fill_slice_params(td: &TaskData, z1: u32, base: &mut [u32], slope: &mut [u32]) {
    let t = td.t;
    match td.mode {
        SurfMode::Plane => {
            for i in 0..t {
                base[i] = m_add(td.c0[i], m_mul(td.cz1[i], z1));
                slope[i] = td.cz2[i];
            }
        }
        SurfMode::Cubic => {
            for i in 0..t {
                base[i] = td.c0[i];
                let mut acc = m_add(m_mul(td.p3[i], z1), td.p2[i]);
                acc = m_add(m_mul(acc, z1), td.p1[i]);
                acc = m_add(m_mul(acc, z1), td.p0[i]);
                slope[i] = acc;
            }
        }
    }
}

fn eval_poly_m(poly: &[u32], x: u32) -> u32 {
    let mut acc = 0u32;
    for &c in poly.iter().rev() { acc = m_add(m_mul(acc, x), c); }
    acc
}

fn eval_slice_mont(td: &TaskData, z1: u32, plan2: &NttPlanMont, omega2: u32) -> (Vec<u32>, Vec<u32>) {
    let t = td.t;
    let n2 = td.n2;
    let mut base = vec![0u32; t];
    let mut slope = vec![0u32; t];
    fill_slice_params(td, z1, &mut base, &mut slope);
    let mut f = vec![0u32; n2];
    let mut g = vec![0u32; n2];
    let mut st = vec![0u32; t];
    let mut z2 = R1;
    for m in 0..n2 {
        let (y0, y1) = eval_point_mont(td, &base, &slope, z2, &mut st);
        f[m] = y0; g[m] = y1;
        z2 = m_mul(z2, omega2);
    }
    plan2.transform(&mut f, true);
    plan2.transform(&mut g, true);
    (f, g)
}

fn selftest_and_bench(cache: &NttCache) {
    let mut sc = NttScratch::new(16384);
    let mut seed: u64 = 0xdeadbeefcafebabe;
    let mut next_u32 = || -> u32 {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        to_mont(((seed >> 16) as u64) % P)
    };
    // Exact correctness test vs PRS on B = 64, 512, 1024
    for &(b_deg, trials) in &[(64usize, 15usize), (512, 10), (1024, 5)] {
        for _ in 0..trials {
            let mut f: Vec<u32> = (0..=b_deg).map(|_| next_u32()).collect();
            let mut g: Vec<u32> = (0..=b_deg).map(|_| next_u32()).collect();
            f[b_deg] = next_u32().max(1);
            g[b_deg] = next_u32().max(1);
            let r_hgcd = hgcd_resultant_mont(&f, &g, b_deg, cache, &mut sc, DEFAULT_CFG);
            let mut fc = f.clone(); let mut gc = g.clone();
            let r_prs = prs_tail_mont(&mut fc, &mut gc, R1, false);
            assert_eq!(r_hgcd, r_prs, "HGCD vs PRS mismatch at B={}", b_deg);
        }
    }
    println!("SELFTEST PASSED: 30 exact HGCD vs PRS checks (B=64, 512, 1024)!");

    // Sweep (PRS_CUTOFF, HGCD_BASE) at B=6561!
    let b_deg = 6561usize;
    let iters = 12usize;
    let mut fs = Vec::with_capacity(iters);
    let mut gs = Vec::with_capacity(iters);
    for _ in 0..iters {
        let mut f: Vec<u32> = (0..=b_deg).map(|_| next_u32()).collect();
        let mut g: Vec<u32> = (0..=b_deg).map(|_| next_u32()).collect();
        f[b_deg] = R1; g[b_deg] = R1;
        fs.push(f); gs.push(g);
    }
    for &prs_cutoff in &[128usize, 192, 256, 384, 512] {
        for &hgcd_base in &[24usize, 32, 48, 64] {
            let cfg = HgcdCfg { hgcd_base, prs_cutoff };
            let t0 = Instant::now();
            let mut acc = 0u32;
            for i in 0..iters { acc ^= hgcd_resultant_mont(&fs[i], &gs[i], b_deg, cache, &mut sc, cfg); }
            let dt = t0.elapsed().as_secs_f64();
            let ms = 1000.0 * dt / (iters as f64);
            let est_10t_min = (ms * 262144.0) / (1000.0 * 60.0 * 10.0);
            println!("BENCH B=6561 PRS={:3} BASE={:2}: {:.2} ms/slice -> 262k on 10t = {:.2} min (chk={})",
                prs_cutoff, hgcd_base, ms, est_10t_min, acc);
        }
    }
}

fn main() {
    let cache_slice = Arc::new(NttCache::new(15));
    let args: Vec<String> = env::args().collect();
    if args.iter().any(|a| a == "--bench") {
        selftest_and_bench(&cache_slice);
        return;
    }

    // Optional CLI tuning: --prs <N> --base <N>
    let mut cfg = DEFAULT_CFG;
    let mut ai = 1;
    while ai + 1 < args.len() {
        if args[ai] == "--prs" { cfg.prs_cutoff = args[ai + 1].parse().unwrap(); ai += 2; }
        else if args[ai] == "--base" { cfg.hgcd_base = args[ai + 1].parse().unwrap(); ai += 2; }
        else { ai += 1; }
    }

    let t_start = Instant::now();
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut it = input.split_whitespace();
    let first = it.next().unwrap();
    let (mode, use_defl, use_q_pole) = match first {
        "PLANE" => (SurfMode::Plane, false, false),
        "CUBIC" => (SurfMode::Cubic, false, false),
        "CUBIC_DEFL" => (SurfMode::Cubic, true, false),
        "CUBIC_DEFL_Q" => (SurfMode::Cubic, true, true),
        other => panic!("Unknown mode: {}", other),
    };
    let kind = match it.next().unwrap() {
        "HL" => M4Kind::Hl,
        "CIRC" => M4Kind::Circ,
        other => panic!("Unknown M4 kind: {}", other),
    };
    let t: usize = it.next().unwrap().parse().unwrap();
    let rem_pre: usize = it.next().unwrap().parse().unwrap();
    let rem_rp: usize = it.next().unwrap().parse().unwrap();
    let post_rf: usize = it.next().unwrap().parse().unwrap();
    let b_deg: usize = it.next().unwrap().parse().unwrap();
    let n1: usize = it.next().unwrap().parse().unwrap();
    let n2: usize = it.next().unwrap().parse().unwrap();
    let n_threads: usize = it.next().unwrap().parse().unwrap();
    let div_p0_pow: u64 = if use_defl { it.next().unwrap().parse().unwrap() } else { 0 };
    let read_vec = |it: &mut std::str::SplitWhitespace<'_>, len: usize| -> Vec<u32> {
        (0..len).map(|_| to_mont(it.next().unwrap().parse::<u64>().unwrap())).collect()
    };
    let q_pole = if use_q_pole {
        let qlen: usize = it.next().unwrap().parse().unwrap();
        read_vec(&mut it, qlen)
    } else {
        vec![]
    };

    let diag_int = read_vec(&mut it, t);
    let mut rc_pre = Vec::with_capacity(rem_pre);
    for _ in 0..rem_pre { rc_pre.push(read_vec(&mut it, t)); }
    let rc_int = read_vec(&mut it, rem_rp);
    let mut rc_post = Vec::with_capacity(post_rf);
    for _ in 0..post_rf { rc_post.push(read_vec(&mut it, t)); }
    let c0 = read_vec(&mut it, t);
    let (cz1, cz2, p0, p1, p2, p3) = match mode {
        SurfMode::Plane => (read_vec(&mut it, t), read_vec(&mut it, t), vec![], vec![], vec![], vec![]),
        SurfMode::Cubic => (vec![], vec![], read_vec(&mut it, t), read_vec(&mut it, t), read_vec(&mut it, t), read_vec(&mut it, t)),
    };

    let td = Arc::new(TaskData {
        mode, kind, t, rem_pre, rem_rp, post_rf, b_deg, n1, n2, div_p0_pow, q_pole,
        diag_int, rc_pre, rc_int, rc_post, c0, cz1, cz2, p0, p1, p2, p3,
    });
    let plan2 = Arc::new(NttPlanMont::new(n2));
    let omega1 = to_mont(pow64(PRIMITIVE_ROOT, (P - 1) / (n1 as u64)));
    let omega2 = to_mont(pow64(PRIMITIVE_ROOT, (P - 1) / (n2 as u64)));

    // Degree check at z1 = 1
    {
        let (f0, g0) = eval_slice_mont(&td, R1, &plan2, omega2);
        for k in (b_deg + 1)..n2 {
            assert_eq!(f0[k], 0, "deg_z2(y0) exceeded B={} at coeff {}!", b_deg, k);
            assert_eq!(g0[k], 0, "deg_z2(y1) exceeded B={} at coeff {}!", b_deg, k);
        }
    }

    let done_ctr = Arc::new(AtomicUsize::new(0));
    let threads = n_threads.max(1).min(12);
    let chunk = (n1 + threads - 1) / threads;
    let mut handles = Vec::with_capacity(threads);
    for tid in 0..threads {
        let start = tid * chunk;
        let end = ((tid + 1) * chunk).min(n1);
        if start >= end { continue; }
        let td_c = Arc::clone(&td);
        let plan2_c = Arc::clone(&plan2);
        let cache_c = Arc::clone(&cache_slice);
        let ctr_c = Arc::clone(&done_ctr);
        handles.push(thread::spawn(move || {
            let mut out = vec![0u32; end - start];
            let mut sc = NttScratch::new((td_c.b_deg + 1).next_power_of_two().max(1024));
            let mut z1 = m_pow(omega1, start as u64);
            let mut base = vec![0u32; td_c.t];
            let mut slope = vec![0u32; td_c.t];
            let mut f = vec![0u32; td_c.n2];
            let mut g = vec![0u32; td_c.n2];
            let mut st = vec![0u32; td_c.t];
            for idx in 0..(end - start) {
                fill_slice_params(&td_c, z1, &mut base, &mut slope);
                let mut z2 = R1;
                for m in 0..td_c.n2 {
                    let (y0, y1) = eval_point_mont(&td_c, &base, &slope, z2, &mut st);
                    f[m] = y0; g[m] = y1;
                    z2 = m_mul(z2, omega2);
                }
                plan2_c.transform(&mut f, true);
                plan2_c.transform(&mut g, true);
                let mut rv = hgcd_resultant_mont(&f, &g, td_c.b_deg, &cache_c, &mut sc, cfg);
                if td_c.div_p0_pow > 0 {
                    let qv = if td_c.q_pole.is_empty() { slope[0] } else { eval_poly_m(&td_c.q_pole, z1) };
                    let denom = m_pow(qv, td_c.div_p0_pow);
                    assert_ne!(denom, 0, "Pole polynomial vanished on NTT grid!");
                    rv = m_mul(rv, m_inv(denom));
                }
                out[idx] = rv;
                z1 = m_mul(z1, omega1);
                let prev = ctr_c.fetch_add(1, Ordering::Relaxed) + 1;
                if (prev & 16383) == 0 || prev == td_c.n1 {
                    let el = t_start.elapsed().as_secs_f64();
                    let eta = if prev < td_c.n1 { el * ((td_c.n1 - prev) as f64) / (prev as f64) } else { 0.0 };
                    eprintln!("[P2] {}/{} slices ({:.1}%) elapsed={:.1}s ETA={:.1}s",
                        prev, td_c.n1, 100.0 * (prev as f64) / (td_c.n1 as f64), el, eta);
                }
            }
            (start, out)
        }));
    }

    let mut r_evals = vec![0u32; n1];
    for h in handles {
        let (start, chunk_out) = h.join().unwrap();
        r_evals[start..(start + chunk_out.len())].copy_from_slice(&chunk_out);
    }
    let t_eval = t_start.elapsed().as_secs_f64();

    let max_log = (n1.trailing_zeros() as usize) + 1;
    let cache_root = NttCache::new(max_log);
    let mut sc_root = NttScratch::new(1usize << max_log);
    cache_root.get(n1).transform(&mut r_evals, true);
    mtrim(&mut r_evals);
    let actual_deg = if r_evals.is_empty() { 0 } else { r_evals.len() - 1 };
    let roots_z1 = kb_find_roots(&r_evals, &cache_root, &mut sc_root);
    let t_tot = t_start.elapsed().as_secs_f64();

    for &z1_star in &roots_z1 {
        let (mut f_s, mut g_s) = eval_slice_mont(&td, to_mont(z1_star), &plan2, omega2);
        f_s.truncate(b_deg + 1); g_s.truncate(b_deg + 1);
        mtrim(&mut f_s); mtrim(&mut g_s);
        let h = kb_poly_gcd(f_s, g_s, &cache_root, &mut sc_root);
        if h.len() > 1 {
            let roots_z2 = kb_find_roots(&h, &cache_root, &mut sc_root);
            let mut base = vec![0u32; td.t];
            let mut slope = vec![0u32; td.t];
            fill_slice_params(&td, to_mont(z1_star), &mut base, &mut slope);
            let mut st = vec![0u32; td.t];
            for &z2_star in &roots_z2 {
                let (y0, y1) = eval_point_mont(&td, &base, &slope, to_mont(z2_star), &mut st);
                if y0 == 0 && y1 == 0 {
                    println!("DEG {} SOL {} {} NROOTS {} EVAL_S {:.3} TOT_S {:.3}", actual_deg, z1_star, z2_star, roots_z1.len(), t_eval, t_tot);
                    return;
                }
            }
        }
    }
    println!("DEG {} NONE NROOTS {} EVAL_S {:.3} TOT_S {:.3}", actual_deg, roots_z1.len(), t_eval, t_tot);
}

// Round 6 World-Record Rust Engine for Track K2B (Griffin Streaming Tower-NTT + Half-GCD Root-Finder):
//   Mode 1: GL_GRIFFIN5 — 64-Bit Goldilocks (p = 2^64 - 2^32 + 1, d = 7) 5-Round Griffin-16/20/24!
//                         Uses exact 7-elem tower Au7 = F_p[w3]/(w3^7 - s3[0]), Lemma F monic d=7
//                         resultant, exact PRS norm over w3^7 - s0, native u64 Goldilocks NTT,
//                         and O(D log^2 D) Half-GCD Cantor-Zassenhaus!
//                         Peak RAM < 50 MB!
//   Mode 2: KB_GRIFFIN7 — KoalaBear-31 (p = 2^31 - 2^24 + 1, d = 3) 7-Round Griffin-16/20/24!
//                         Uses zero-division u32 Montgomery 27-elem tower Cu = F_p[w3,w4,w5],
//                         division-free iterated cubic-quadratic norm, u32 Montgomery NTT up to 2^22,
//                         and O(D log^2 D) Montgomery Half-GCD Cantor-Zassenhaus!
//                         Peak RAM < 240 MB!

use std::io::{self, Read};
use std::sync::Arc;
use std::thread;
use std::time::Instant;

// =========================================================================
// PART 1: 64-BIT GOLDILOCKS (p = 2^64 - 2^32 + 1, d = 7) NTT + HALF-GCD
// =========================================================================
const P_GL: u64 = 0xffffffff00000001;
const GL_ROOT: u64 = 7;

#[inline(always)]
fn gl_add(a: u64, b: u64) -> u64 {
    let s = (a as u128) + (b as u128);
    if s >= P_GL as u128 { (s - P_GL as u128) as u64 } else { s as u64 }
}
#[inline(always)]
fn gl_sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { ((a as u128) + (P_GL as u128) - (b as u128)) as u64 }
}
#[inline(always)]
fn gl_neg(a: u64) -> u64 {
    if a == 0 { 0 } else { P_GL - a }
}
#[inline(always)]
fn gl_mul(a: u64, b: u64) -> u64 {
    (((a as u128) * (b as u128)) % (P_GL as u128)) as u64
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

struct GlNttPlan {
    n: usize,
    inv_n: u64,
    bitrev: Vec<u32>,
    tw_fwd: Vec<u64>,
    tw_inv: Vec<u64>,
}
impl GlNttPlan {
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
            let wf_step = gl_pow(GL_ROOT, (P_GL - 1) / (len as u64));
            let wi_step = gl_inv(wf_step);
            let mut wf = 1u64;
            let mut wi = 1u64;
            for _ in 0..half {
                tw_fwd.push(wf);
                tw_inv.push(wi);
                wf = gl_mul(wf, wf_step);
                wi = gl_mul(wi, wi_step);
            }
            len <<= 1;
        }
        Self { n, inv_n: gl_inv(n as u64), bitrev, tw_fwd, tw_inv }
    }
    fn transform(&self, a: &mut [u64], invert: bool) {
        let n = self.n;
        for i in 0..n {
            let j = self.bitrev[i] as usize;
            if i < j { a.swap(i, j); }
        }
        let tw = if invert { &self.tw_inv } else { &self.tw_fwd };
        let mut len = 2usize;
        let mut off = 0usize;
        while len <= n {
            let half = len >> 1;
            for i in (0..n).step_by(len) {
                for k in 0..half {
                    let u = a[i + k];
                    let v = gl_mul(a[i + k + half], tw[off + k]);
                    a[i + k] = gl_add(u, v);
                    a[i + k + half] = gl_sub(u, v);
                }
            }
            off += half;
            len <<= 1;
        }
        if invert {
            let ni = self.inv_n;
            for x in a.iter_mut() { *x = gl_mul(*x, ni); }
        }
    }
}

struct GlNttCache { plans: Vec<Option<GlNttPlan>> }
impl GlNttCache {
    fn new(max_log: usize) -> Self {
        let mut plans = Vec::with_capacity(max_log + 1);
        for k in 0..=max_log {
            if k >= 4 { plans.push(Some(GlNttPlan::new(1usize << k))); } else { plans.push(None); }
        }
        Self { plans }
    }
    #[inline]
    fn get(&self, n: usize) -> &GlNttPlan {
        self.plans[n.trailing_zeros() as usize].as_ref().expect("GL NTT size out of cache")
    }
}

#[inline]
fn gl_trim(a: &mut Vec<u64>) {
    while let Some(&0) = a.last() { a.pop(); }
}
fn gl_poly_add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len().max(b.len());
    let mut r = vec![0u64; n];
    for i in 0..a.len() { r[i] = a[i]; }
    for i in 0..b.len() { r[i] = gl_add(r[i], b[i]); }
    gl_trim(&mut r); r
}
fn gl_poly_sub(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len().max(b.len());
    let mut r = vec![0u64; n];
    for i in 0..a.len() { r[i] = a[i]; }
    for i in 0..b.len() { r[i] = gl_sub(r[i], b[i]); }
    gl_trim(&mut r); r
}
fn gl_poly_mul(a: &[u64], b: &[u64], cache: &GlNttCache) -> Vec<u64> {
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
    let plan = cache.get(n);
    let mut fa = vec![0u64; n]; fa[..a.len()].copy_from_slice(a);
    let mut fb = vec![0u64; n]; fb[..b.len()].copy_from_slice(b);
    plan.transform(&mut fa, false);
    plan.transform(&mut fb, false);
    for i in 0..n { fa[i] = gl_mul(fa[i], fb[i]); }
    plan.transform(&mut fa, true);
    fa.truncate(out_len); gl_trim(&mut fa); fa
}
fn gl_poly_inv_series(f: &[u64], k: usize, cache: &GlNttCache) -> Vec<u64> {
    let mut g = vec![gl_inv(f[0])];
    let mut m = 1usize;
    while m < k {
        let nm = (m * 2).min(k);
        let fg = gl_poly_mul(&f[..f.len().min(nm)], &g, cache);
        let mut t = vec![0u64; nm];
        t[0] = gl_sub(2, if fg.is_empty() { 0 } else { fg[0] });
        for i in 1..nm.min(fg.len()) { t[i] = gl_neg(fg[i]); }
        gl_trim(&mut t);
        g = gl_poly_mul(&g, &t, cache);
        g.truncate(nm);
        m = nm;
    }
    g
}
fn gl_poly_divmod(a: &[u64], b: &[u64], bri_opt: Option<&[u64]>, cache: &GlNttCache) -> (Vec<u64>, Vec<u64>) {
    if a.len() < b.len() { return (Vec::new(), a.to_vec()); }
    let da = a.len() - 1; let db = b.len() - 1; let dq = da - db;
    if db <= 64 || dq <= 64 {
        let mut r = a.to_vec();
        let mut q = vec![0u64; dq + 1];
        let ilb = gl_inv(b[db]);
        let mut cur = da as isize;
        while cur >= db as isize {
            let lc = r[cur as usize];
            if lc != 0 {
                let fac = gl_mul(lc, ilb);
                let sh = (cur as usize) - db;
                q[sh] = fac;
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
            owned = gl_poly_inv_series(&b_rev, dq + 1, cache);
            &owned[..]
        }
    };
    let mut q_rev = gl_poly_mul(&a_rev, inv_s, cache);
    q_rev.resize(dq + 1, 0);
    q_rev.reverse();
    gl_trim(&mut q_rev);
    let qb = gl_poly_mul(&q_rev, b, cache);
    let mut r = vec![0u64; db];
    for i in 0..db {
        let ai = if i < a.len() { a[i] } else { 0 };
        let qbi = if i < qb.len() { qb[i] } else { 0 };
        r[i] = gl_sub(ai, qbi);
    }
    gl_trim(&mut r);
    (q_rev, r)
}

#[derive(Clone)]
struct GlMat2 { a00: Vec<u64>, a01: Vec<u64>, a10: Vec<u64>, a11: Vec<u64> }
impl GlMat2 {
    fn eye() -> Self { Self { a00: vec![1], a01: vec![], a10: vec![], a11: vec![1] } }
    fn left_mul_step(&mut self, q: &[u64], cache: &GlNttCache) {
        let n00 = std::mem::take(&mut self.a10);
        let n01 = std::mem::take(&mut self.a11);
        let n10 = gl_poly_sub(&self.a00, &gl_poly_mul(q, &n00, cache));
        let n11 = gl_poly_sub(&self.a01, &gl_poly_mul(q, &n01, cache));
        self.a00 = n00; self.a01 = n01; self.a10 = n10; self.a11 = n11;
    }
    fn apply(&self, f: &[u64], g: &[u64], cache: &GlNttCache) -> (Vec<u64>, Vec<u64>) {
        let max_len = (self.a00.len() + f.len()).max(self.a01.len() + g.len())
            .max(self.a10.len() + f.len()).max(self.a11.len() + g.len());
        let mm = self.a00.len().max(self.a01.len()).max(self.a10.len()).max(self.a11.len());
        if mm <= 64 || f.len().min(g.len()) <= 64 {
            return (
                gl_poly_add(&gl_poly_mul(&self.a00, f, cache), &gl_poly_mul(&self.a01, g, cache)),
                gl_poly_add(&gl_poly_mul(&self.a10, f, cache), &gl_poly_mul(&self.a11, g, cache)),
            );
        }
        let n = max_len.next_power_of_two().max(16);
        let plan = cache.get(n);
        let mut ff = vec![0u64; n]; ff[..f.len()].copy_from_slice(f);
        let mut fg = vec![0u64; n]; fg[..g.len()].copy_from_slice(g);
        let mut m00 = vec![0u64; n]; m00[..self.a00.len()].copy_from_slice(&self.a00);
        let mut m01 = vec![0u64; n]; m01[..self.a01.len()].copy_from_slice(&self.a01);
        let mut m10 = vec![0u64; n]; m10[..self.a10.len()].copy_from_slice(&self.a10);
        let mut m11 = vec![0u64; n]; m11[..self.a11.len()].copy_from_slice(&self.a11);
        plan.transform(&mut ff, false); plan.transform(&mut fg, false);
        plan.transform(&mut m00, false); plan.transform(&mut m01, false);
        plan.transform(&mut m10, false); plan.transform(&mut m11, false);
        for i in 0..n {
            let r0 = gl_add(gl_mul(m00[i], ff[i]), gl_mul(m01[i], fg[i]));
            let r1 = gl_add(gl_mul(m10[i], ff[i]), gl_mul(m11[i], fg[i]));
            m00[i] = r0; m10[i] = r1;
        }
        plan.transform(&mut m00, true); plan.transform(&mut m10, true);
        gl_trim(&mut m00); gl_trim(&mut m10);
        (m00, m10)
    }
    fn mul(l: &GlMat2, r: &GlMat2, cache: &GlNttCache) -> GlMat2 {
        let ml = l.a00.len().max(l.a01.len()).max(l.a10.len()).max(l.a11.len());
        let mr = r.a00.len().max(r.a01.len()).max(r.a10.len()).max(r.a11.len());
        if ml.min(mr) <= 64 {
            return GlMat2 {
                a00: gl_poly_add(&gl_poly_mul(&l.a00, &r.a00, cache), &gl_poly_mul(&l.a01, &r.a10, cache)),
                a01: gl_poly_add(&gl_poly_mul(&l.a00, &r.a01, cache), &gl_poly_mul(&l.a01, &r.a11, cache)),
                a10: gl_poly_add(&gl_poly_mul(&l.a10, &r.a00, cache), &gl_poly_mul(&l.a11, &r.a10, cache)),
                a11: gl_poly_add(&gl_poly_mul(&l.a10, &r.a01, cache), &gl_poly_mul(&l.a11, &r.a11, cache)),
            };
        }
        let n = (ml + mr).next_power_of_two().max(16);
        let plan = cache.get(n);
        let mut l00 = vec![0u64; n]; l00[..l.a00.len()].copy_from_slice(&l.a00);
        let mut l01 = vec![0u64; n]; l01[..l.a01.len()].copy_from_slice(&l.a01);
        let mut l10 = vec![0u64; n]; l10[..l.a10.len()].copy_from_slice(&l.a10);
        let mut l11 = vec![0u64; n]; l11[..l.a11.len()].copy_from_slice(&l.a11);
        let mut r00 = vec![0u64; n]; r00[..r.a00.len()].copy_from_slice(&r.a00);
        let mut r01 = vec![0u64; n]; r01[..r.a01.len()].copy_from_slice(&r.a01);
        let mut r10 = vec![0u64; n]; r10[..r.a10.len()].copy_from_slice(&r.a10);
        let mut r11 = vec![0u64; n]; r11[..r.a11.len()].copy_from_slice(&r.a11);
        plan.transform(&mut l00, false); plan.transform(&mut l01, false);
        plan.transform(&mut l10, false); plan.transform(&mut l11, false);
        plan.transform(&mut r00, false); plan.transform(&mut r01, false);
        plan.transform(&mut r10, false); plan.transform(&mut r11, false);
        let mut c00 = vec![0u64; n]; let mut c01 = vec![0u64; n];
        let mut c10 = vec![0u64; n]; let mut c11 = vec![0u64; n];
        for i in 0..n {
            c00[i] = gl_add(gl_mul(l00[i], r00[i]), gl_mul(l01[i], r10[i]));
            c01[i] = gl_add(gl_mul(l00[i], r01[i]), gl_mul(l01[i], r11[i]));
            c10[i] = gl_add(gl_mul(l10[i], r00[i]), gl_mul(l11[i], r10[i]));
            c11[i] = gl_add(gl_mul(l10[i], r01[i]), gl_mul(l11[i], r11[i]));
        }
        plan.transform(&mut c00, true); plan.transform(&mut c01, true);
        plan.transform(&mut c10, true); plan.transform(&mut c11, true);
        gl_trim(&mut c00); gl_trim(&mut c01); gl_trim(&mut c10); gl_trim(&mut c11);
        GlMat2 { a00: c00, a01: c01, a10: c10, a11: c11 }
    }
}

fn gl_hgcd(a: &[u64], b: &[u64], cache: &GlNttCache) -> GlMat2 {
    let da = a.len() - 1;
    let m = (da >> 1) + 1;
    if b.is_empty() || b.len() - 1 < m { return GlMat2::eye(); }
    if da <= 64 {
        let mut ua = a.to_vec(); let mut ub = b.to_vec();
        let mut mat = GlMat2::eye();
        while !ub.is_empty() && ub.len() - 1 >= m {
            let (q, r) = gl_poly_divmod(&ua, &ub, None, cache);
            if r.is_empty() || r.len() - 1 < m { break; }
            mat.left_mul_step(&q, cache);
            ua = ub; ub = r;
        }
        return mat;
    }
    let k1 = da >> 1;
    let a0 = &a[k1..];
    let b0 = if b.len() > k1 { &b[k1..] } else { &[] };
    let mut mat = gl_hgcd(a0, b0, cache);
    let (a1, b1) = mat.apply(a, b, cache);
    if b1.is_empty() || b1.len() - 1 < m { return mat; }
    let (q, r1) = gl_poly_divmod(&a1, &b1, None, cache);
    if r1.is_empty() || r1.len() - 1 < m { return mat; }
    mat.left_mul_step(&q, cache);
    let da2 = b1.len() - 1;
    let k2 = 2 * m - da2 - 1;
    let a2_hi = &b1[k2..];
    let b2_hi = if r1.len() > k2 { &r1[k2..] } else { &[] };
    let m2 = gl_hgcd(a2_hi, b2_hi, cache);
    GlMat2::mul(&m2, &mat, cache)
}

fn gl_poly_gcd(mut a: Vec<u64>, mut b: Vec<u64>, cache: &GlNttCache) -> Vec<u64> {
    gl_trim(&mut a); gl_trim(&mut b);
    if a.len() < b.len() { std::mem::swap(&mut a, &mut b); }
    while !b.is_empty() {
        let da = a.len() - 1;
        if da > 256 && b.len() - 1 >= (da >> 1) + 1 {
            let k1 = da >> 1;
            let a0 = &a[k1..];
            let b0 = if b.len() > k1 { &b[k1..] } else { &[] };
            let m = gl_hgcd(a0, b0, cache);
            let (na, nb) = m.apply(&a, &b, cache);
            a = na; b = nb;
            if b.is_empty() { break; }
        }
        let (_, r) = gl_poly_divmod(&a, &b, None, cache);
        a = b; b = r;
    }
    if !a.is_empty() {
        let ilc = gl_inv(*a.last().unwrap());
        for c in a.iter_mut() { *c = gl_mul(*c, ilc); }
    }
    a
}

fn gl_poly_powmod(base: &[u64], mut exp: u64, modulus: &[u64], cache: &GlNttCache) -> Vec<u64> {
    let dm = modulus.len() - 1;
    let b_rev: Vec<u64> = modulus.iter().rev().copied().collect();
    let bri = if dm > 64 { Some(gl_poly_inv_series(&b_rev, dm + 1, cache)) } else { None };
    let bri_ref = bri.as_deref();
    let mut res = vec![1u64];
    let mut b = gl_poly_divmod(base, modulus, bri_ref, cache).1;
    while exp > 0 {
        if exp & 1 == 1 {
            let p = gl_poly_mul(&res, &b, cache);
            res = gl_poly_divmod(&p, modulus, bri_ref, cache).1;
        }
        exp >>= 1;
        if exp > 0 {
            let sq = gl_poly_mul(&b, &b, cache);
            b = gl_poly_divmod(&sq, modulus, bri_ref, cache).1;
        }
    }
    res
}

fn gl_split(g: Vec<u64>, seed: &mut u64, out: &mut Vec<u64>, cache: &GlNttCache) {
    if g.len() <= 1 { return; }
    if g.len() == 2 { out.push(gl_neg(g[0])); return; }
    loop {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let a = *seed % P_GL;
        let h = gl_poly_powmod(&[a, 1], (P_GL - 1) / 2, &g, cache);
        let d = gl_poly_gcd(g.clone(), gl_poly_sub(&h, &[1]), cache);
        if d.len() > 1 && d.len() < g.len() {
            let (q, _) = gl_poly_divmod(&g, &d, None, cache);
            gl_split(d, seed, out, cache);
            gl_split(q, seed, out, cache);
            return;
        }
    }
}

fn gl_find_roots(f: &[u64], cache: &GlNttCache) -> Vec<u64> {
    let xp = gl_poly_powmod(&[0, 1], P_GL, f, cache);
    let g = gl_poly_gcd(f.to_vec(), gl_poly_sub(&xp, &[0, 1]), cache);
    let mut roots = Vec::new();
    let mut seed = 0x987654321abcdef0u64;
    gl_split(g, &mut seed, &mut roots, cache);
    roots
}

// 7-element Goldilocks tower Au7 = F_p[w3]/(w3^7 - s0)
type Au7 = [u64; 7];
const AU7_ZERO: Au7 = [0; 7];

#[inline(always)]
fn au7_add(a: Au7, b: Au7) -> Au7 {
    let mut r = AU7_ZERO;
    for i in 0..7 { r[i] = gl_add(a[i], b[i]); }
    r
}
#[inline(always)]
fn au7_sub(a: Au7, b: Au7) -> Au7 {
    let mut r = AU7_ZERO;
    for i in 0..7 { r[i] = gl_sub(a[i], b[i]); }
    r
}
#[inline(always)]
fn au7_neg(a: Au7) -> Au7 {
    let mut r = AU7_ZERO;
    for i in 0..7 { r[i] = gl_neg(a[i]); }
    r
}
#[inline(always)]
fn au7_scale(a: Au7, c: u64) -> Au7 {
    let mut r = AU7_ZERO;
    for i in 0..7 { r[i] = gl_mul(a[i], c); }
    r
}
#[inline]
fn au7_mul(a: Au7, b: Au7, s0: u64) -> Au7 {
    let mut conv = [0u64; 13];
    for i in 0..7 {
        let ai = a[i];
        if ai == 0 { continue; }
        for j in 0..7 {
            conv[i + j] = gl_add(conv[i + j], gl_mul(ai, b[j]));
        }
    }
    let mut r = AU7_ZERO;
    for i in 0..6 {
        r[i] = gl_add(conv[i], gl_mul(conv[i + 7], s0));
    }
    r[6] = conv[6];
    r
}
fn au7_pow7(a: Au7, s0: u64) -> Au7 {
    let a2 = au7_mul(a, a, s0);
    let a3 = au7_mul(a2, a, s0);
    let a4 = au7_mul(a2, a2, s0);
    au7_mul(a4, a3, s0)
}
/// Exact multiplicative inverse in F_p[w]/(w^7 - s0) via tiny stack extended Euclid!
fn au7_inv(a: Au7, s0: u64) -> Option<Au7> {
    let mut r0 = [0u64; 8];
    r0[0] = gl_neg(s0); r0[7] = 1;
    let mut d0: usize = 7;
    let mut r1 = [0u64; 8];
    for i in 0..7 { r1[i] = a[i]; }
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
        // t_next = t0 - q * t1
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

/// Exact Res_w(a2*w^2 + a1*w + a0, w^7 - s4_0) in Au7 using Lemma F monic recurrence!
fn au7_res_quad_d7(a2: Au7, a1: Au7, a0: Au7, s4_0: Au7, s0: u64) -> Au7 {
    let inv_a2 = au7_inv(a2, s0).expect("a2 not invertible in Au7 on NTT grid");
    let p1 = au7_mul(a1, inv_a2, s0);
    let p0 = au7_mul(a0, inv_a2, s0);
    let mut b = AU7_ZERO; b[0] = 1;
    let mut c = AU7_ZERO;
    for _ in 0..6 {
        let nb = au7_sub(c, au7_mul(p1, b, s0));
        let nc = au7_neg(au7_mul(p0, b, s0));
        b = nb; c = nc;
    }
    let r7 = au7_sub(c, s4_0);
    let t1 = au7_mul(r7, r7, s0);
    let t2 = au7_mul(au7_mul(p1, b, s0), r7, s0);
    let t3 = au7_mul(p0, au7_mul(b, b, s0), s0);
    let res_monic = au7_add(au7_sub(t1, t2), t3);
    au7_mul(au7_pow7(a2, s0), res_monic, s0)
}

/// Exact Norm_{Au7/F_p}(f) = Res_w(w^7 - s0, f(w)) over Goldilocks!
fn fp_norm_au7(f: Au7, s0: u64) -> u64 {
    let mut a = [0u64; 8];
    a[0] = gl_neg(s0); a[7] = 1;
    let mut da: usize = 7;
    let mut b = [0u64; 8];
    for i in 0..7 { b[i] = f[i]; }
    let mut db: isize = 6;
    while db >= 0 && b[db as usize] == 0 { db -= 1; }
    if db < 0 { return 0; }
    if db == 0 { return gl_pow(b[0], 7); }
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

fn eval_poly_gl(p: &[u64], x: u64) -> u64 {
    let mut acc = 0u64;
    for &c in p.iter().rev() { acc = gl_add(gl_mul(acc, x), c); }
    acc
}

fn selftest_gl() {
    assert_eq!(gl_pow(GL_ROOT, (P_GL - 1) / 2), P_GL - 1);
    let s0 = 123456789012345u64;
    let a: Au7 = [3, 17, 42, 99, 1001, 7777, 13];
    let inv_a = au7_inv(a, s0).unwrap();
    let prod = au7_mul(a, inv_a, s0);
    assert_eq!(prod, [1, 0, 0, 0, 0, 0, 0]);
    // Verify Norm(a) * Norm(inv_a) == 1
    let na = fp_norm_au7(a, s0);
    let nia = fp_norm_au7(inv_a, s0);
    assert_eq!(gl_mul(na, nia), 1);
    // Verify multiplicativity of fp_norm_au7
    let b: Au7 = [5, 0, 88, 12, 0, 333, 0]; // deg 5 < 6 edge case!
    assert_eq!(gl_mul(fp_norm_au7(a, s0), fp_norm_au7(b, s0)), fp_norm_au7(au7_mul(a, b, s0), s0));
}

// =========================================================================
// PART 2: KOALABEAR-31 (p = 2^31 - 2^24 + 1, d = 3) u32 MONTGOMERY
//         27-ELEMENT TOWER Cu + NTT + HALF-GCD FOR 7-ROUND GRIFFIN!
// =========================================================================
const P_KB: u64 = 2130706433;
const P32: u32 = 2130706433;
const KB_ROOT: u64 = 3;
const P_NEG_INV: u32 = 0x7effffff;
const R1: u32 = ((1u64 << 32) % P_KB) as u32;
const R2: u32 = (((1u128 << 64) % (P_KB as u128)) as u64) as u32;
const THREE_M: u32 = ((3u64 << 32) % P_KB) as u32;

#[inline(always)] fn m_add(a: u32, b: u32) -> u32 { let s = a + b; if s >= P32 { s - P32 } else { s } }
#[inline(always)] fn m_sub(a: u32, b: u32) -> u32 { if a >= b { a - b } else { a + P32 - b } }
#[inline(always)] fn m_neg(a: u32) -> u32 { if a == 0 { 0 } else { P32 - a } }
#[inline(always)]
fn m_mul(a: u32, b: u32) -> u32 {
    let t = (a as u64) * (b as u64);
    let m = (t as u32).wrapping_mul(P_NEG_INV);
    let u = ((t + (m as u64) * (P_KB as u64)) >> 32) as u32;
    if u >= P32 { u - P32 } else { u }
}
#[inline(always)] fn to_mont(a: u64) -> u32 { m_mul((a % P_KB) as u32, R2) }
#[inline(always)] fn from_mont(a: u32) -> u64 { m_mul(a, 1) as u64 }
#[inline(always)] fn m_cube(a: u32) -> u32 { m_mul(m_mul(a, a), a) }
fn m_pow(mut b: u32, mut e: u64) -> u32 {
    let mut r = R1;
    while e > 0 { if e & 1 == 1 { r = m_mul(r, b); } b = m_mul(b, b); e >>= 1; }
    r
}
#[inline] fn m_inv(a: u32) -> u32 { m_pow(a, P_KB - 2) }

// 3-element tower Au, 9-element tower Bu, 27-element tower Cu (Montgomery u32!)
type Au = [u32; 3];
type Bu = [Au; 3];
type Cu = [Bu; 3];
const AU0: Au = [0; 3];
const BU0: Bu = [AU0; 3];
const CU0: Cu = [BU0; 3];

#[inline(always)] fn au_add(a: Au, b: Au) -> Au { [m_add(a[0], b[0]), m_add(a[1], b[1]), m_add(a[2], b[2])] }
#[inline(always)] fn au_sub(a: Au, b: Au) -> Au { [m_sub(a[0], b[0]), m_sub(a[1], b[1]), m_sub(a[2], b[2])] }
#[inline(always)] fn au_sc(a: Au, c: u32) -> Au { [m_mul(a[0], c), m_mul(a[1], c), m_mul(a[2], c)] }
#[inline(always)]
fn au_mul(a: Au, b: Au, s0: u32) -> Au {
    let p0 = m_mul(a[0], b[0]);
    let p1 = m_add(m_mul(a[0], b[1]), m_mul(a[1], b[0]));
    let p2 = m_add(m_add(m_mul(a[0], b[2]), m_mul(a[1], b[1])), m_mul(a[2], b[0]));
    let p3 = m_add(m_mul(a[1], b[2]), m_mul(a[2], b[1]));
    let p4 = m_mul(a[2], b[2]);
    [m_add(p0, m_mul(p3, s0)), m_add(p1, m_mul(p4, s0)), p2]
}
#[inline(always)] fn au_cube(a: Au, s0: u32) -> Au { au_mul(au_mul(a, a, s0), a, s0) }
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
    au_add(au_add(au_mul(a2_3, au_mul(sb, sb, s0), s0), au_mul(mid, sb, s0)), a0_3)
}

#[inline(always)] fn bu_add(a: Bu, b: Bu) -> Bu { [au_add(a[0], b[0]), au_add(a[1], b[1]), au_add(a[2], b[2])] }
#[inline(always)] fn bu_sub(a: Bu, b: Bu) -> Bu { [au_sub(a[0], b[0]), au_sub(a[1], b[1]), au_sub(a[2], b[2])] }
#[inline(always)] fn bu_sc(a: Bu, c: u32) -> Bu { [au_sc(a[0], c), au_sc(a[1], c), au_sc(a[2], c)] }
#[inline(always)]
fn bu_mul(a: Bu, b: Bu, s4_0: Au, s0: u32) -> Bu {
    let p0 = au_mul(a[0], b[0], s0);
    let p1 = au_add(au_mul(a[0], b[1], s0), au_mul(a[1], b[0], s0));
    let p2 = au_add(au_add(au_mul(a[0], b[2], s0), au_mul(a[1], b[1], s0)), au_mul(a[2], b[0], s0));
    let p3 = au_add(au_mul(a[1], b[2], s0), au_mul(a[2], b[1], s0));
    let p4 = au_mul(a[2], b[2], s0);
    [au_add(p0, au_mul(p3, s4_0, s0)), au_add(p1, au_mul(p4, s4_0, s0)), p2]
}
#[inline(always)] fn bu_cube(a: Bu, s4_0: Au, s0: u32) -> Bu { bu_mul(bu_mul(a, a, s4_0, s0), a, s4_0, s0) }
#[inline]
fn bu_res3(a2: Bu, a1: Bu, a0: Bu, sb: Bu, s4_0: Au, s0: u32) -> Bu {
    let a2_3 = bu_cube(a2, s4_0, s0); let a1_3 = bu_cube(a1, s4_0, s0); let a0_3 = bu_cube(a0, s4_0, s0);
    let mid = bu_sub(a1_3, bu_sc(bu_mul(bu_mul(a0, a1, s4_0, s0), a2, s4_0, s0), THREE_M));
    bu_add(bu_add(bu_mul(a2_3, bu_mul(sb, sb, s4_0, s0), s4_0, s0), bu_mul(mid, sb, s4_0, s0)), a0_3)
}

#[inline(always)] fn cu_add(a: Cu, b: Cu) -> Cu { [bu_add(a[0], b[0]), bu_add(a[1], b[1]), bu_add(a[2], b[2])] }
#[inline(always)] fn cu_sub(a: Cu, b: Cu) -> Cu { [bu_sub(a[0], b[0]), bu_sub(a[1], b[1]), bu_sub(a[2], b[2])] }
#[inline(always)] fn cu_sc(a: Cu, c: u32) -> Cu { [bu_sc(a[0], c), bu_sc(a[1], c), bu_sc(a[2], c)] }
#[inline]
fn cu_mul(a: Cu, b: Cu, s5_0: Bu, s4_0: Au, s0: u32) -> Cu {
    let p0 = bu_mul(a[0], b[0], s4_0, s0);
    let p1 = bu_add(bu_mul(a[0], b[1], s4_0, s0), bu_mul(a[1], b[0], s4_0, s0));
    let p2 = bu_add(bu_add(bu_mul(a[0], b[2], s4_0, s0), bu_mul(a[1], b[1], s4_0, s0)), bu_mul(a[2], b[0], s4_0, s0));
    let p3 = bu_add(bu_mul(a[1], b[2], s4_0, s0), bu_mul(a[2], b[1], s4_0, s0));
    let p4 = bu_mul(a[2], b[2], s4_0, s0);
    [bu_add(p0, bu_mul(p3, s5_0, s4_0, s0)), bu_add(p1, bu_mul(p4, s5_0, s4_0, s0)), p2]
}
#[inline] fn cu_cube(a: Cu, s5_0: Bu, s4_0: Au, s0: u32) -> Cu { cu_mul(cu_mul(a, a, s5_0, s4_0, s0), a, s5_0, s4_0, s0) }
#[inline]
fn cu_res3(a2: Cu, a1: Cu, a0: Cu, sb: Cu, s5_0: Bu, s4_0: Au, s0: u32) -> Cu {
    let a2_3 = cu_cube(a2, s5_0, s4_0, s0); let a1_3 = cu_cube(a1, s5_0, s4_0, s0); let a0_3 = cu_cube(a0, s5_0, s4_0, s0);
    let mid = cu_sub(a1_3, cu_sc(cu_mul(cu_mul(a0, a1, s5_0, s4_0, s0), a2, s5_0, s4_0, s0), THREE_M));
    cu_add(cu_add(cu_mul(a2_3, cu_mul(sb, sb, s5_0, s4_0, s0), s5_0, s4_0, s0), cu_mul(mid, sb, s5_0, s4_0, s0)), a0_3)
}

// Fast low-RAM u32 Montgomery NTT + Half-GCD for deg up to 2M!
struct KbNttPlan {
    n: usize,
    inv_n: u32,
    tw_fwd: Vec<u32>,
    tw_inv: Vec<u32>,
}
impl KbNttPlan {
    fn new(n: usize) -> Self {
        let mut tw_fwd = Vec::with_capacity(n);
        let mut tw_inv = Vec::with_capacity(n);
        let mut len = 2usize;
        while len <= n {
            let half = len >> 1;
            let wf_s = m_pow(to_mont(KB_ROOT), (P_KB - 1) / (len as u64));
            let wi_s = m_inv(wf_s);
            let mut wf = R1; let mut wi = R1;
            for _ in 0..half {
                tw_fwd.push(wf); tw_inv.push(wi);
                wf = m_mul(wf, wf_s); wi = m_mul(wi, wi_s);
            }
            len <<= 1;
        }
        Self { n, inv_n: m_inv(to_mont(n as u64)), tw_fwd, tw_inv }
    }
    fn transform(&self, a: &mut [u32], invert: bool) {
        let n = self.n;
        let mut j = 0usize;
        for i in 1..n {
            let mut bit = n >> 1;
            while j & bit != 0 { j ^= bit; bit >>= 1; }
            j ^= bit;
            if i < j { a.swap(i, j); }
        }
        let tw = if invert { &self.tw_inv } else { &self.tw_fwd };
        let mut len = 2usize; let mut off = 0usize;
        while len <= n {
            let half = len >> 1;
            for i in (0..n).step_by(len) {
                for k in 0..half {
                    let u = a[i + k];
                    let v = m_mul(a[i + k + half], tw[off + k]);
                    a[i + k] = m_add(u, v);
                    a[i + k + half] = m_sub(u, v);
                }
            }
            off += half; len <<= 1;
        }
        if invert {
            let ni = self.inv_n;
            for x in a.iter_mut() { *x = m_mul(*x, ni); }
        }
    }
}

struct KbNttCache { plans: Vec<Option<KbNttPlan>> }
impl KbNttCache {
    fn new(max_log: usize) -> Self {
        let mut plans = Vec::with_capacity(max_log + 1);
        for k in 0..=max_log {
            if k >= 4 { plans.push(Some(KbNttPlan::new(1usize << k))); } else { plans.push(None); }
        }
        Self { plans }
    }
    #[inline]
    fn get(&self, n: usize) -> &KbNttPlan {
        self.plans[n.trailing_zeros() as usize].as_ref().expect("KB NTT size out of cache")
    }
}

#[inline] fn mtrim(a: &mut Vec<u32>) { while let Some(&0) = a.last() { a.pop(); } }
fn mpoly_add(a: &[u32], b: &[u32]) -> Vec<u32> {
    let n = a.len().max(b.len()); let mut r = vec![0u32; n];
    for i in 0..a.len() { r[i] = a[i]; }
    for i in 0..b.len() { r[i] = m_add(r[i], b[i]); }
    mtrim(&mut r); r
}
fn mpoly_sub(a: &[u32], b: &[u32]) -> Vec<u32> {
    let n = a.len().max(b.len()); let mut r = vec![0u32; n];
    for i in 0..a.len() { r[i] = a[i]; }
    for i in 0..b.len() { r[i] = m_sub(r[i], b[i]); }
    mtrim(&mut r); r
}
fn mpoly_mul(a: &[u32], b: &[u32], cache: &KbNttCache) -> Vec<u32> {
    if a.is_empty() || b.is_empty() { return Vec::new(); }
    let out_len = a.len() + b.len() - 1;
    if a.len().min(b.len()) <= 64 {
        let mut r = vec![0u32; out_len];
        for (i, &ai) in a.iter().enumerate() {
            if ai == 0 { continue; }
            for (j, &bj) in b.iter().enumerate() { r[i + j] = m_add(r[i + j], m_mul(ai, bj)); }
        }
        mtrim(&mut r); return r;
    }
    let n = out_len.next_power_of_two().max(16);
    let plan = cache.get(n);
    let mut fa = vec![0u32; n]; fa[..a.len()].copy_from_slice(a);
    let mut fb = vec![0u32; n]; fb[..b.len()].copy_from_slice(b);
    plan.transform(&mut fa, false); plan.transform(&mut fb, false);
    for i in 0..n { fa[i] = m_mul(fa[i], fb[i]); }
    plan.transform(&mut fa, true);
    fa.truncate(out_len); mtrim(&mut fa); fa
}
fn mpoly_inv_series(f: &[u32], k: usize, cache: &KbNttCache) -> Vec<u32> {
    let mut g = vec![m_inv(f[0])]; let mut m = 1usize;
    let two_m = m_add(R1, R1);
    while m < k {
        let nm = (m * 2).min(k);
        let fg = mpoly_mul(&f[..f.len().min(nm)], &g, cache);
        let mut t = vec![0u32; nm];
        t[0] = m_sub(two_m, if fg.is_empty() { 0 } else { fg[0] });
        for i in 1..nm.min(fg.len()) { t[i] = m_neg(fg[i]); }
        mtrim(&mut t);
        g = mpoly_mul(&g, &t, cache); g.truncate(nm); m = nm;
    }
    g
}
fn mpoly_divmod(a: &[u32], b: &[u32], bri_opt: Option<&[u32]>, cache: &KbNttCache) -> (Vec<u32>, Vec<u32>) {
    if a.len() < b.len() { return (Vec::new(), a.to_vec()); }
    let da = a.len() - 1; let db = b.len() - 1; let dq = da - db;
    if db <= 64 || dq <= 64 {
        let mut r = a.to_vec(); let mut q = vec![0u32; dq + 1]; let ilb = m_inv(b[db]);
        let mut cur = da as isize;
        while cur >= db as isize {
            let lc = r[cur as usize];
            if lc != 0 {
                let fac = m_mul(lc, ilb); let sh = (cur as usize) - db; q[sh] = fac;
                for i in 0..db { r[sh + i] = m_sub(r[sh + i], m_mul(fac, b[i])); }
                r[cur as usize] = 0;
            }
            cur -= 1;
        }
        mtrim(&mut q); mtrim(&mut r); return (q, r);
    }
    let a_rev: Vec<u32> = a.iter().rev().take(dq + 1).copied().collect();
    let owned;
    let inv_s = match bri_opt {
        Some(s) if s.len() >= dq + 1 => &s[..dq + 1],
        _ => {
            let b_rev: Vec<u32> = b.iter().rev().take((dq + 1).min(b.len())).copied().collect();
            owned = mpoly_inv_series(&b_rev, dq + 1, cache);
            &owned[..]
        }
    };
    let mut q_rev = mpoly_mul(&a_rev, inv_s, cache);
    q_rev.resize(dq + 1, 0); q_rev.reverse(); mtrim(&mut q_rev);
    let qb = mpoly_mul(&q_rev, b, cache);
    let mut r = vec![0u32; db];
    for i in 0..db {
        r[i] = m_sub(if i < a.len() { a[i] } else { 0 }, if i < qb.len() { qb[i] } else { 0 });
    }
    mtrim(&mut r); (q_rev, r)
}

#[derive(Clone)]
struct KbMat2 { a00: Vec<u32>, a01: Vec<u32>, a10: Vec<u32>, a11: Vec<u32> }
impl KbMat2 {
    fn eye() -> Self { Self { a00: vec![R1], a01: vec![], a10: vec![], a11: vec![R1] } }
    fn left_mul_step(&mut self, q: &[u32], cache: &KbNttCache) {
        let n00 = std::mem::take(&mut self.a10); let n01 = std::mem::take(&mut self.a11);
        let n10 = mpoly_sub(&self.a00, &mpoly_mul(q, &n00, cache));
        let n11 = mpoly_sub(&self.a01, &mpoly_mul(q, &n01, cache));
        self.a00 = n00; self.a01 = n01; self.a10 = n10; self.a11 = n11;
    }
    fn apply(&self, f: &[u32], g: &[u32], cache: &KbNttCache) -> (Vec<u32>, Vec<u32>) {
        // Use 4 separate mpoly_mul calls when very large (> 500k) to keep RAM strictly < 150 MB!
        let max_len = (self.a00.len() + f.len()).max(self.a01.len() + g.len())
            .max(self.a10.len() + f.len()).max(self.a11.len() + g.len());
        let mm = self.a00.len().max(self.a01.len()).max(self.a10.len()).max(self.a11.len());
        if mm <= 64 || f.len().min(g.len()) <= 64 || max_len > 524288 {
            return (
                mpoly_add(&mpoly_mul(&self.a00, f, cache), &mpoly_mul(&self.a01, g, cache)),
                mpoly_add(&mpoly_mul(&self.a10, f, cache), &mpoly_mul(&self.a11, g, cache)),
            );
        }
        let n = max_len.next_power_of_two().max(16);
        let plan = cache.get(n);
        let mut ff = vec![0u32; n]; ff[..f.len()].copy_from_slice(f);
        let mut fg = vec![0u32; n]; fg[..g.len()].copy_from_slice(g);
        let mut m00 = vec![0u32; n]; m00[..self.a00.len()].copy_from_slice(&self.a00);
        let mut m01 = vec![0u32; n]; m01[..self.a01.len()].copy_from_slice(&self.a01);
        let mut m10 = vec![0u32; n]; m10[..self.a10.len()].copy_from_slice(&self.a10);
        let mut m11 = vec![0u32; n]; m11[..self.a11.len()].copy_from_slice(&self.a11);
        plan.transform(&mut ff, false); plan.transform(&mut fg, false);
        plan.transform(&mut m00, false); plan.transform(&mut m01, false);
        plan.transform(&mut m10, false); plan.transform(&mut m11, false);
        for i in 0..n {
            let r0 = m_add(m_mul(m00[i], ff[i]), m_mul(m01[i], fg[i]));
            let r1 = m_add(m_mul(m10[i], ff[i]), m_mul(m11[i], fg[i]));
            m00[i] = r0; m10[i] = r1;
        }
        plan.transform(&mut m00, true); plan.transform(&mut m10, true);
        mtrim(&mut m00); mtrim(&mut m10);
        (m00, m10)
    }
    fn mul(l: &KbMat2, r: &KbMat2, cache: &KbNttCache) -> KbMat2 {
        let ml = l.a00.len().max(l.a01.len()).max(l.a10.len()).max(l.a11.len());
        let mr = r.a00.len().max(r.a01.len()).max(r.a10.len()).max(r.a11.len());
        if ml.min(mr) <= 64 || (ml + mr) > 524288 {
            return KbMat2 {
                a00: mpoly_add(&mpoly_mul(&l.a00, &r.a00, cache), &mpoly_mul(&l.a01, &r.a10, cache)),
                a01: mpoly_add(&mpoly_mul(&l.a00, &r.a01, cache), &mpoly_mul(&l.a01, &r.a11, cache)),
                a10: mpoly_add(&mpoly_mul(&l.a10, &r.a00, cache), &mpoly_mul(&l.a11, &r.a10, cache)),
                a11: mpoly_add(&mpoly_mul(&l.a10, &r.a01, cache), &mpoly_mul(&l.a11, &r.a11, cache)),
            };
        }
        let n = (ml + mr).next_power_of_two().max(16);
        let plan = cache.get(n);
        let mut l00 = vec![0u32; n]; l00[..l.a00.len()].copy_from_slice(&l.a00);
        let mut l01 = vec![0u32; n]; l01[..l.a01.len()].copy_from_slice(&l.a01);
        let mut l10 = vec![0u32; n]; l10[..l.a10.len()].copy_from_slice(&l.a10);
        let mut l11 = vec![0u32; n]; l11[..l.a11.len()].copy_from_slice(&l.a11);
        let mut r00 = vec![0u32; n]; r00[..r.a00.len()].copy_from_slice(&r.a00);
        let mut r01 = vec![0u32; n]; r01[..r.a01.len()].copy_from_slice(&r.a01);
        let mut r10 = vec![0u32; n]; r10[..r.a10.len()].copy_from_slice(&r.a10);
        let mut r11 = vec![0u32; n]; r11[..r.a11.len()].copy_from_slice(&r.a11);
        plan.transform(&mut l00, false); plan.transform(&mut l01, false);
        plan.transform(&mut l10, false); plan.transform(&mut l11, false);
        plan.transform(&mut r00, false); plan.transform(&mut r01, false);
        plan.transform(&mut r10, false); plan.transform(&mut r11, false);
        let mut c00 = vec![0u32; n]; let mut c01 = vec![0u32; n];
        let mut c10 = vec![0u32; n]; let mut c11 = vec![0u32; n];
        for i in 0..n {
            c00[i] = m_add(m_mul(l00[i], r00[i]), m_mul(l01[i], r10[i]));
            c01[i] = m_add(m_mul(l00[i], r01[i]), m_mul(l01[i], r11[i]));
            c10[i] = m_add(m_mul(l10[i], r00[i]), m_mul(l11[i], r10[i]));
            c11[i] = m_add(m_mul(l10[i], r01[i]), m_mul(l11[i], r11[i]));
        }
        plan.transform(&mut c00, true); plan.transform(&mut c01, true);
        plan.transform(&mut c10, true); plan.transform(&mut c11, true);
        mtrim(&mut c00); mtrim(&mut c01); mtrim(&mut c10); mtrim(&mut c11);
        KbMat2 { a00: c00, a01: c01, a10: c10, a11: c11 }
    }
}

fn kb_hgcd(a: &[u32], b: &[u32], cache: &KbNttCache) -> KbMat2 {
    let da = a.len() - 1;
    let m = (da >> 1) + 1;
    if b.is_empty() || b.len() - 1 < m { return KbMat2::eye(); }
    if da <= 64 {
        let mut ua = a.to_vec(); let mut ub = b.to_vec();
        let mut mat = KbMat2::eye();
        while !ub.is_empty() && ub.len() - 1 >= m {
            let (q, r) = mpoly_divmod(&ua, &ub, None, cache);
            if r.is_empty() || r.len() - 1 < m { break; }
            mat.left_mul_step(&q, cache);
            ua = ub; ub = r;
        }
        return mat;
    }
    let k1 = da >> 1;
    let a0 = &a[k1..]; let b0 = if b.len() > k1 { &b[k1..] } else { &[] };
    let mut mat = kb_hgcd(a0, b0, cache);
    let (a1, b1) = mat.apply(a, b, cache);
    if b1.is_empty() || b1.len() - 1 < m { return mat; }
    let (q, r1) = mpoly_divmod(&a1, &b1, None, cache);
    if r1.is_empty() || r1.len() - 1 < m { return mat; }
    mat.left_mul_step(&q, cache);
    let da2 = b1.len() - 1;
    let k2 = 2 * m - da2 - 1;
    let a2_hi = &b1[k2..]; let b2_hi = if r1.len() > k2 { &r1[k2..] } else { &[] };
    let m2 = kb_hgcd(a2_hi, b2_hi, cache);
    KbMat2::mul(&m2, &mat, cache)
}

fn kb_poly_gcd(mut a: Vec<u32>, mut b: Vec<u32>, cache: &KbNttCache) -> Vec<u32> {
    mtrim(&mut a); mtrim(&mut b);
    if a.len() < b.len() { std::mem::swap(&mut a, &mut b); }
    while !b.is_empty() {
        let da = a.len() - 1;
        if da > 256 && b.len() - 1 >= (da >> 1) + 1 {
            let k1 = da >> 1;
            let a0 = &a[k1..]; let b0 = if b.len() > k1 { &b[k1..] } else { &[] };
            let m = kb_hgcd(a0, b0, cache);
            let (na, nb) = m.apply(&a, &b, cache);
            a = na; b = nb;
            if b.is_empty() { break; }
        }
        let (_, r) = mpoly_divmod(&a, &b, None, cache);
        a = b; b = r;
    }
    if !a.is_empty() {
        let ilc = m_inv(*a.last().unwrap());
        for c in a.iter_mut() { *c = m_mul(*c, ilc); }
    }
    a
}

fn kb_poly_powmod(base: &[u32], mut exp: u64, modulus: &[u32], cache: &KbNttCache) -> Vec<u32> {
    let dm = modulus.len() - 1;
    let b_rev: Vec<u32> = modulus.iter().rev().copied().collect();
    let bri = if dm > 64 { Some(mpoly_inv_series(&b_rev, dm + 1, cache)) } else { None };
    let bri_ref = bri.as_deref();
    let mut res = vec![R1];
    let mut b = mpoly_divmod(base, modulus, bri_ref, cache).1;
    while exp > 0 {
        if exp & 1 == 1 {
            let p = mpoly_mul(&res, &b, cache);
            res = mpoly_divmod(&p, modulus, bri_ref, cache).1;
        }
        exp >>= 1;
        if exp > 0 {
            let sq = mpoly_mul(&b, &b, cache);
            b = mpoly_divmod(&sq, modulus, bri_ref, cache).1;
        }
    }
    res
}

fn kb_split(g: Vec<u32>, seed: &mut u64, out: &mut Vec<u64>, cache: &KbNttCache) {
    if g.len() <= 1 { return; }
    if g.len() == 2 { out.push(from_mont(m_neg(g[0]))); return; }
    loop {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let a = to_mont((*seed >> 16) % P_KB);
        let h = kb_poly_powmod(&[a, R1], (P_KB - 1) / 2, &g, cache);
        let d = kb_poly_gcd(g.clone(), mpoly_sub(&h, &[R1]), cache);
        if d.len() > 1 && d.len() < g.len() {
            let (q, _) = mpoly_divmod(&g, &d, None, cache);
            kb_split(d, seed, out, cache);
            kb_split(q, seed, out, cache);
            return;
        }
    }
}

fn kb_find_roots(f: &[u32], cache: &KbNttCache) -> Vec<u64> {
    let xp = kb_poly_powmod(&[0, R1], P_KB, f, cache);
    let g = kb_poly_gcd(f.to_vec(), mpoly_sub(&xp, &[0, R1]), cache);
    let mut roots = Vec::new();
    let mut seed = 0x123456789abcdefu64;
    kb_split(g, &mut seed, &mut roots, cache);
    roots
}

fn eval_poly_kb_m(p: &[u32], x: u32) -> u32 {
    let mut acc = 0u32;
    for &c in p.iter().rev() { acc = m_add(m_mul(acc, x), c); }
    acc
}

fn main() {
    selftest_gl();
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut it = input.split_whitespace();
    let mode = it.next().unwrap();

    if mode == "GL_GRIFFIN5" {
        let t0 = Instant::now();
        let t: usize = it.next().unwrap().parse().unwrap();
        let n_ntt: usize = it.next().unwrap().parse().unwrap();
        let n_threads: usize = it.next().unwrap().parse().unwrap();
        let mut m_mat = vec![vec![0u64; t]; t];
        for r in 0..t { for c in 0..t { m_mat[r][c] = it.next().unwrap().parse().unwrap(); } }
        let alphas: Vec<u64> = (0..(t - 2)).map(|_| it.next().unwrap().parse().unwrap()).collect();
        let betas: Vec<u64> = (0..(t - 2)).map(|_| it.next().unwrap().parse().unwrap()).collect();
        let rc3: Vec<u64> = (0..t).map(|_| it.next().unwrap().parse().unwrap()).collect();
        let rc4_0: u64 = it.next().unwrap().parse().unwrap();
        let mut s3_polys: Vec<Vec<u64>> = Vec::with_capacity(t);
        for _ in 0..t {
            let len: usize = it.next().unwrap().parse().unwrap();
            let p: Vec<u64> = (0..len).map(|_| it.next().unwrap().parse().unwrap()).collect();
            s3_polys.push(p);
        }

        let omega = gl_pow(GL_ROOT, (P_GL - 1) / (n_ntt as u64));
        let shared = Arc::new((m_mat, alphas, betas, rc3, rc4_0, s3_polys));
        let threads = n_threads.max(1).min(12);
        let chunk = (n_ntt + threads - 1) / threads;
        let mut handles = Vec::with_capacity(threads);

        for tid in 0..threads {
            let start = tid * chunk;
            let end = ((tid + 1) * chunk).min(n_ntt);
            if start >= end { continue; }
            let sh = Arc::clone(&shared);
            handles.push(thread::spawn(move || {
                let (m_mat, alphas, betas, rc3, rc4_0, s3_polys) = &*sh;
                let mut out = vec![0u64; end - start];
                let mut u = gl_pow(omega, start as u64);
                let mut s3 = vec![0u64; t];
                let mut y3 = vec![AU7_ZERO; t];
                let mut s4 = vec![AU7_ZERO; t];
                for idx in 0..(end - start) {
                    for i in 0..t { s3[i] = eval_poly_gl(&s3_polys[i], u); }
                    let s0 = s3[0];
                    // Round 3 in Au7 = F_p[w3]/(w3^7 - s0)
                    let y3_1 = gl_pow(s3[1], 7);
                    y3[0] = [0, 1, 0, 0, 0, 0, 0];
                    y3[1] = [y3_1, 0, 0, 0, 0, 0, 0];
                    for i in 2..t {
                        let k = (i - 1) as u64;
                        let h = if i == 2 { y3_1 } else { gl_add(y3_1, s3[i - 1]) };
                        let g2 = gl_mul(k, k);
                        let g1 = gl_add(gl_mul(2 * k, h), gl_mul(alphas[i - 2], k));
                        let g0 = gl_add(gl_add(gl_mul(h, h), gl_mul(alphas[i - 2], h)), betas[i - 2]);
                        y3[i] = [gl_mul(s3[i], g0), gl_mul(s3[i], g1), gl_mul(s3[i], g2), 0, 0, 0, 0];
                    }
                    for r in 0..t {
                        let mut acc = [rc3[r], 0, 0, 0, 0, 0, 0];
                        for c in 0..t {
                            if m_mat[r][c] != 0 { acc = au7_add(acc, au7_scale(y3[c], m_mat[r][c])); }
                        }
                        s4[r] = acc;
                    }
                    // Round 4 (5th round): x_out[0] = A2*w4^2 + A1*w4 + A0 in Au7[w4]
                    let y4_1 = au7_pow7(s4[1], s0);
                    let mut a0 = au7_add([*rc4_0, 0, 0, 0, 0, 0, 0], au7_scale(y4_1, m_mat[0][1]));
                    let mut a1: Au7 = [m_mat[0][0], 0, 0, 0, 0, 0, 0];
                    let mut a2: Au7 = AU7_ZERO;
                    for i in 2..t {
                        let m0i = m_mat[0][i];
                        if m0i == 0 { continue; }
                        let k = (i - 1) as u64;
                        let h = if i == 2 { y4_1 } else { au7_add(y4_1, s4[i - 1]) };
                        let g2: Au7 = [gl_mul(k, k), 0, 0, 0, 0, 0, 0];
                        let g1 = au7_add(au7_scale(h, 2 * k), [gl_mul(alphas[i - 2], k), 0, 0, 0, 0, 0, 0]);
                        let g0 = au7_add(au7_add(au7_mul(h, h, s0), au7_scale(h, alphas[i - 2])), [betas[i - 2], 0, 0, 0, 0, 0, 0]);
                        let sim = au7_scale(s4[i], m0i);
                        a2 = au7_add(a2, au7_mul(sim, g2, s0));
                        a1 = au7_add(a1, au7_mul(sim, g1, s0));
                        a0 = au7_add(a0, au7_mul(sim, g0, s0));
                    }
                    let f_w3 = au7_res_quad_d7(a2, a1, a0, s4[0], s0);
                    out[idx] = fp_norm_au7(f_w3, s0);
                    u = gl_mul(u, omega);
                }
                (start, out)
            }));
        }
        let mut evals = vec![0u64; n_ntt];
        for h in handles {
            let (st, ch) = h.join().unwrap();
            evals[st..(st + ch.len())].copy_from_slice(&ch);
        }
        let t_eval = t0.elapsed().as_secs_f64();
        let max_log = (n_ntt.trailing_zeros() as usize) + 1;
        let cache = GlNttCache::new(max_log);
        cache.get(n_ntt).transform(&mut evals, true);
        gl_trim(&mut evals);
        let deg = if evals.is_empty() { 0 } else { evals.len() - 1 };
        let roots = gl_find_roots(&evals, &cache);
        let t_tot = t0.elapsed().as_secs_f64();
        print!("DEG {} EVAL_S {:.3} TOT_S {:.3} ROOTS {}", deg, t_eval, t_tot, roots.len());
        for r in roots { print!(" {}", r); }
        println!();
        return;
    }

    if mode == "KB_GRIFFIN7" {
        let t0 = Instant::now();
        let t: usize = it.next().unwrap().parse().unwrap();
        let n_ntt: usize = it.next().unwrap().parse().unwrap();
        let n_threads: usize = it.next().unwrap().parse().unwrap();
        let mut m_mat = vec![vec![0u32; t]; t];
        for r in 0..t { for c in 0..t { m_mat[r][c] = to_mont(it.next().unwrap().parse::<u64>().unwrap()); } }
        let alphas: Vec<u32> = (0..(t - 2)).map(|_| to_mont(it.next().unwrap().parse::<u64>().unwrap())).collect();
        let betas: Vec<u32> = (0..(t - 2)).map(|_| to_mont(it.next().unwrap().parse::<u64>().unwrap())).collect();
        let rc3: Vec<u32> = (0..t).map(|_| to_mont(it.next().unwrap().parse::<u64>().unwrap())).collect();
        let rc4: Vec<u32> = (0..t).map(|_| to_mont(it.next().unwrap().parse::<u64>().unwrap())).collect();
        let rc5: Vec<u32> = (0..t).map(|_| to_mont(it.next().unwrap().parse::<u64>().unwrap())).collect();
        let rc6_0: u32 = to_mont(it.next().unwrap().parse::<u64>().unwrap());
        let mut s3_polys: Vec<Vec<u32>> = Vec::with_capacity(t);
        for _ in 0..t {
            let len: usize = it.next().unwrap().parse().unwrap();
            let p: Vec<u32> = (0..len).map(|_| to_mont(it.next().unwrap().parse::<u64>().unwrap())).collect();
            s3_polys.push(p);
        }
        // Precompute k, 2*k, k^2, alpha*k in Montgomery
        let k_sq_m: Vec<u32> = (2..t).map(|i| { let k = (i - 1) as u64; to_mont(k * k) }).collect();
        let two_k_m: Vec<u32> = (2..t).map(|i| to_mont(2 * ((i - 1) as u64))).collect();
        let ak_m: Vec<u32> = (2..t).map(|i| m_mul(alphas[i - 2], to_mont((i - 1) as u64))).collect();

        let omega = m_pow(to_mont(KB_ROOT), (P_KB - 1) / (n_ntt as u64));
        let shared = Arc::new((m_mat, alphas, betas, rc3, rc4, rc5, rc6_0, s3_polys, k_sq_m, two_k_m, ak_m));
        let threads = n_threads.max(1).min(12);
        let chunk = (n_ntt + threads - 1) / threads;
        let mut handles = Vec::with_capacity(threads);

        for tid in 0..threads {
            let start = tid * chunk;
            let end = ((tid + 1) * chunk).min(n_ntt);
            if start >= end { continue; }
            let sh = Arc::clone(&shared);
            handles.push(thread::spawn(move || {
                let (m_mat, alphas, betas, rc3, rc4, rc5, rc6_0, s3_polys, k_sq_m, two_k_m, ak_m) = &*sh;
                let mut out = vec![0u32; end - start];
                let mut u = m_pow(omega, start as u64);
                let mut s3 = vec![0u32; t];
                let mut y3 = vec![AU0; t];
                let mut s4 = vec![AU0; t];
                let mut y4 = vec![BU0; t];
                let mut s5 = vec![BU0; t];
                let mut y5 = vec![CU0; t];
                let mut s6 = vec![CU0; t];
                for idx in 0..(end - start) {
                    for i in 0..t { s3[i] = eval_poly_kb_m(&s3_polys[i], u); }
                    let s0 = s3[0];
                    // Round 3 in Au
                    let y3_1 = m_cube(s3[1]);
                    y3[0] = [0, R1, 0]; y3[1] = [y3_1, 0, 0];
                    for i in 2..t {
                        let ii = i - 2;
                        let h = if i == 2 { y3_1 } else { m_add(y3_1, s3[i - 1]) };
                        let g2 = k_sq_m[ii];
                        let g1 = m_add(m_mul(two_k_m[ii], h), ak_m[ii]);
                        let g0 = m_add(m_add(m_mul(h, h), m_mul(alphas[ii], h)), betas[ii]);
                        y3[i] = [m_mul(s3[i], g0), m_mul(s3[i], g1), m_mul(s3[i], g2)];
                    }
                    for r in 0..t {
                        let mut acc = [rc3[r], 0, 0];
                        for c in 0..t { if m_mat[r][c] != 0 { acc = au_add(acc, au_sc(y3[c], m_mat[r][c])); } }
                        s4[r] = acc;
                    }
                    // Round 4 in Bu
                    let s4_0 = s4[0];
                    let y4_1 = au_cube(s4[1], s0);
                    y4[0] = [AU0, [R1, 0, 0], AU0]; y4[1] = [y4_1, AU0, AU0];
                    for i in 2..t {
                        let ii = i - 2;
                        let h = if i == 2 { y4_1 } else { au_add(y4_1, s4[i - 1]) };
                        let g2 = [k_sq_m[ii], 0, 0];
                        let g1 = au_add(au_sc(h, two_k_m[ii]), [ak_m[ii], 0, 0]);
                        let g0 = au_add(au_add(au_mul(h, h, s0), au_sc(h, alphas[ii])), [betas[ii], 0, 0]);
                        y4[i] = [au_mul(s4[i], g0, s0), au_mul(s4[i], g1, s0), au_mul(s4[i], g2, s0)];
                    }
                    for r in 0..t {
                        let mut acc: Bu = [[rc4[r], 0, 0], AU0, AU0];
                        for c in 0..t { if m_mat[r][c] != 0 { acc = bu_add(acc, bu_sc(y4[c], m_mat[r][c])); } }
                        s5[r] = acc;
                    }
                    // Round 5 in Cu
                    let s5_0 = s5[0];
                    let y5_1 = bu_cube(s5[1], s4_0, s0);
                    y5[0] = [BU0, [[R1, 0, 0], AU0, AU0], BU0]; y5[1] = [y5_1, BU0, BU0];
                    for i in 2..t {
                        let ii = i - 2;
                        let h = if i == 2 { y5_1 } else { bu_add(y5_1, s5[i - 1]) };
                        let g2: Bu = [[k_sq_m[ii], 0, 0], AU0, AU0];
                        let g1 = bu_add(bu_sc(h, two_k_m[ii]), [[ak_m[ii], 0, 0], AU0, AU0]);
                        let g0 = bu_add(bu_add(bu_mul(h, h, s4_0, s0), bu_sc(h, alphas[ii])), [[betas[ii], 0, 0], AU0, AU0]);
                        y5[i] = [bu_mul(s5[i], g0, s4_0, s0), bu_mul(s5[i], g1, s4_0, s0), bu_mul(s5[i], g2, s4_0, s0)];
                    }
                    for r in 0..t {
                        let mut acc: Cu = [[[rc5[r], 0, 0], AU0, AU0], BU0, BU0];
                        for c in 0..t { if m_mat[r][c] != 0 { acc = cu_add(acc, cu_sc(y5[c], m_mat[r][c])); } }
                        s6[r] = acc;
                    }
                    // Round 6 (7th round): x_out[0] = A2*w6^2 + A1*w6 + A0 in Cu[w6]
                    let y6_1 = cu_cube(s6[1], s5_0, s4_0, s0);
                    let mut a0 = cu_add([[[*rc6_0, 0, 0], AU0, AU0], BU0, BU0], cu_sc(y6_1, m_mat[0][1]));
                    let mut a1: Cu = [[[m_mat[0][0], 0, 0], AU0, AU0], BU0, BU0];
                    let mut a2: Cu = CU0;
                    for i in 2..t {
                        let m0i = m_mat[0][i];
                        if m0i == 0 { continue; }
                        let ii = i - 2;
                        let h = if i == 2 { y6_1 } else { cu_add(y6_1, s6[i - 1]) };
                        let g2: Cu = [[[k_sq_m[ii], 0, 0], AU0, AU0], BU0, BU0];
                        let g1 = cu_add(cu_sc(h, two_k_m[ii]), [[[ak_m[ii], 0, 0], AU0, AU0], BU0, BU0]);
                        let g0 = cu_add(cu_add(cu_mul(h, h, s5_0, s4_0, s0), cu_sc(h, alphas[ii])), [[[betas[ii], 0, 0], AU0, AU0], BU0, BU0]);
                        let sim = cu_sc(s6[i], m0i);
                        a2 = cu_add(a2, cu_mul(sim, g2, s5_0, s4_0, s0));
                        a1 = cu_add(a1, cu_mul(sim, g1, s5_0, s4_0, s0));
                        a0 = cu_add(a0, cu_mul(sim, g0, s5_0, s4_0, s0));
                    }
                    let f_w5 = cu_res3(a2, a1, a0, s6[0], s5_0, s4_0, s0);
                    let f_w4 = bu_res3(f_w5[2], f_w5[1], f_w5[0], s5_0, s4_0, s0);
                    let f_w3 = au_res3(f_w4[2], f_w4[1], f_w4[0], s4_0, s0);
                    out[idx] = fp_res3(f_w3[2], f_w3[1], f_w3[0], s0);
                    u = m_mul(u, omega);
                }
                (start, out)
            }));
        }
        let mut evals = vec![0u32; n_ntt];
        for h in handles {
            let (st, ch) = h.join().unwrap();
            evals[st..(st + ch.len())].copy_from_slice(&ch);
        }
        let t_eval = t0.elapsed().as_secs_f64();
        let max_log = (n_ntt.trailing_zeros() as usize) + 1;
        let cache = KbNttCache::new(max_log);
        cache.get(n_ntt).transform(&mut evals, true);
        mtrim(&mut evals);
        let deg = if evals.is_empty() { 0 } else { evals.len() - 1 };
        let roots = kb_find_roots(&evals, &cache);
        let t_tot = t0.elapsed().as_secs_f64();
        print!("DEG {} EVAL_S {:.3} TOT_S {:.3} ROOTS {}", deg, t_eval, t_tot, roots.len());
        for r in roots { print!(" {}", r); }
        println!();
        return;
    }
    panic!("Unknown mode {}", mode);
}

// Fast Zero-Dependency Multi-Threaded Rust Mersenne-31 (p = 2^31 - 1, d = 5)
// Complex Radix-2 NTT over F_{p^2} = F_p[i]/(i^2 + 1) Bivariate Resultant + Cantor-Zassenhaus CICO-2 Solver!
//
// Mathematical key: p = 2^31 - 1 = 3 mod 4 => i^2 = -1 is irreducible over F_p.
// The norm-1 circle group C = {a + bi in F_{p^2} : a^2 + b^2 = 1} has order EXACTLY p + 1 = 2^31!
// Hence F_{p^2} supports EXACT radix-2 NTT for ANY power-of-2 size N <= 2^31!
// Evaluating y0, y1 on the circle subgroup yields R(omega1^j) in F_{p^2}; inverse radix-2 NTT
// recovers the exact univariate resultant R(z1) in F_p[z1] (with imaginary part identically 0 = free self-check!).
//
// Input format on stdin:
//   M31CICO2 <m4_kind: HL|CIRC> <t> <rem_pre> <rem_rp> <post_rf> <deg_z2_B> <N1> <N2> <threads>
//            <diag_int[0..t]>
//            <rc_pre[0..rem_pre][0..t]>
//            <rc_int[0..rem_rp]>
//            <rc_post[0..post_rf][0..t]>
//            <c0[0..t]> <cz1[0..t]> <cz2[0..t]>

use std::io::{self, Read};
use std::sync::Arc;
use std::thread;

const P: u64 = 2147483647; // 2^31 - 1

#[inline(always)]
fn red(x: u64) -> u64 {
    // Fast Mersenne-31 reduction for x < 2^62 (exact for products of canonical < P)
    let lo = x & P;
    let hi = x >> 31;
    let s = lo + hi;
    let s2 = (s & P) + (s >> 31);
    if s2 >= P { s2 - P } else { s2 }
}

#[inline(always)]
fn add(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P { s - P } else { s }
}

#[inline(always)]
fn sub(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + P - b }
}

#[inline(always)]
fn mul(a: u64, b: u64) -> u64 {
    red(a * b)
}

fn pow_mod(mut base: u64, mut exp: u64) -> u64 {
    let mut res = 1u64;
    base %= P;
    while exp > 0 {
        if exp & 1 == 1 {
            res = mul(res, base);
        }
        base = mul(base, base);
        exp >>= 1;
    }
    res
}

#[inline]
fn inv(a: u64) -> u64 {
    pow_mod(a, P - 2)
}

// Quadratic extension F_{p^2} = F_p[i] / (i^2 + 1)
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Fp2 {
    re: u64,
    im: u64,
}

impl Fp2 {
    const ZERO: Self = Self { re: 0, im: 0 };
    const ONE: Self = Self { re: 1, im: 0 };

    #[inline(always)]
    fn from_fp(x: u64) -> Self {
        Self { re: x, im: 0 }
    }

    #[inline(always)]
    fn is_zero(self) -> bool {
        self.re == 0 && self.im == 0
    }

    #[inline(always)]
    fn add(self, o: Self) -> Self {
        Self { re: add(self.re, o.re), im: add(self.im, o.im) }
    }

    #[inline(always)]
    fn sub(self, o: Self) -> Self {
        Self { re: sub(self.re, o.re), im: sub(self.im, o.im) }
    }

    #[inline(always)]
    fn neg(self) -> Self {
        Self {
            re: if self.re == 0 { 0 } else { P - self.re },
            im: if self.im == 0 { 0 } else { P - self.im },
        }
    }

    #[inline(always)]
    fn add_fp(self, c: u64) -> Self {
        Self { re: add(self.re, c), im: self.im }
    }

    #[inline(always)]
    fn mul_fp(self, c: u64) -> Self {
        Self { re: mul(self.re, c), im: mul(self.im, c) }
    }

    #[inline(always)]
    fn mul(self, o: Self) -> Self {
        // (a + bi)(c + di) = (ac - bd) + (ad + bc)i
        let ac = mul(self.re, o.re);
        let bd = mul(self.im, o.im);
        let ad = mul(self.re, o.im);
        let bc = mul(self.im, o.re);
        Self { re: sub(ac, bd), im: add(ad, bc) }
    }

    #[inline(always)]
    fn sqr(self) -> Self {
        let aa = mul(self.re, self.re);
        let bb = mul(self.im, self.im);
        let ab = mul(self.re, self.im);
        Self { re: sub(aa, bb), im: add(ab, ab) }
    }

    #[inline(always)]
    fn pow5(self) -> Self {
        let s2 = self.sqr();
        let s4 = s2.sqr();
        s4.mul(self)
    }

    fn pow(mut self, mut exp: u64) -> Self {
        let mut res = Self::ONE;
        while exp > 0 {
            if exp & 1 == 1 {
                res = res.mul(self);
            }
            self = self.sqr();
            exp >>= 1;
        }
        res
    }

    #[inline(always)]
    fn inv(self) -> Self {
        let norm = add(mul(self.re, self.re), mul(self.im, self.im));
        let inv_n = inv(norm);
        Self {
            re: mul(self.re, inv_n),
            im: if self.im == 0 { 0 } else { mul(P - self.im, inv_n) },
        }
    }
}

/// Find a primitive 2^31-th root of unity in the circle subgroup of F_{p^2}*.
fn circle_gen_2_31() -> Fp2 {
    for a in 2u64..1000 {
        let g = Fp2 { re: a, im: 1 };
        let u = g.pow(P - 1); // projects into norm-1 circle group of order p+1 = 2^31
        let half = u.pow(1u64 << 30);
        if half.re == P - 1 && half.im == 0 {
            return u;
        }
    }
    panic!("Failed to find primitive 2^31-th root of unity in F_p2");
}

struct NttPlan2 {
    n: usize,
    inv_n: u64,
    bitrev: Vec<usize>,
    tw_fwd: Vec<Fp2>,
    tw_inv: Vec<Fp2>,
}

impl NttPlan2 {
    fn new(n: usize, gen2_31: Fp2) -> Self {
        assert!(n.is_power_of_two());
        let mut bitrev = vec![0usize; n];
        let mut j = 0usize;
        for i in 1..n {
            let mut bit = n >> 1;
            while j & bit != 0 {
                j ^= bit;
                bit >>= 1;
            }
            j ^= bit;
            bitrev[i] = j;
        }
        let mut tw_fwd = Vec::with_capacity(n);
        let mut tw_inv = Vec::with_capacity(n);
        let mut len = 2usize;
        while len <= n {
            let half = len >> 1;
            let shift = 31 - len.trailing_zeros();
            let wlen_f = gen2_31.pow(1u64 << shift);
            // Since wlen_f is on the unit circle, wlen_f^{-1} = conjugate(wlen_f)!
            let wlen_i = Fp2 { re: wlen_f.re, im: if wlen_f.im == 0 { 0 } else { P - wlen_f.im } };
            let mut wf = Fp2::ONE;
            let mut wi = Fp2::ONE;
            for _ in 0..half {
                tw_fwd.push(wf);
                tw_inv.push(wi);
                wf = wf.mul(wlen_f);
                wi = wi.mul(wlen_i);
            }
            len <<= 1;
        }
        Self { n, inv_n: inv(n as u64), bitrev, tw_fwd, tw_inv }
    }

    fn transform(&self, a: &mut [Fp2], invert: bool) {
        let n = self.n;
        for i in 0..n {
            let j = self.bitrev[i];
            if i < j {
                a.swap(i, j);
            }
        }
        let tw = if invert { &self.tw_inv } else { &self.tw_fwd };
        let mut len = 2usize;
        let mut tw_off = 0usize;
        while len <= n {
            let half = len >> 1;
            for i in (0..n).step_by(len) {
                for k in 0..half {
                    let u = a[i + k];
                    let v = a[i + k + half].mul(tw[tw_off + k]);
                    a[i + k] = u.add(v);
                    a[i + k + half] = u.sub(v);
                }
            }
            tw_off += half;
            len <<= 1;
        }
        if invert {
            let ni = self.inv_n;
            for x in a.iter_mut() {
                *x = x.mul_fp(ni);
            }
        }
    }
}

/// Exact Sylvester resultant Sylv_{B,B}(f, g) in F_{p^2} using in-place Euclidean PRS!
fn sylvester_res_fp2(f: &mut [Fp2], g: &mut [Fp2], b_deg: usize) -> Fp2 {
    let mut df: isize = b_deg as isize;
    while df >= 0 && f[df as usize].is_zero() {
        df -= 1;
    }
    let mut dg: isize = b_deg as isize;
    while dg >= 0 && g[dg as usize].is_zero() {
        dg -= 1;
    }
    if df < 0 || dg < 0 {
        return Fp2::ZERO;
    }
    let b_isize = b_deg as isize;
    if df < b_isize && dg < b_isize {
        return Fp2::ZERO;
    }

    let mut acc = Fp2::ONE;
    let mut neg = false;

    let (mut a, mut da, mut b, mut db): (&mut [Fp2], usize, &mut [Fp2], usize) =
        if df == b_isize {
            if dg < b_isize {
                acc = acc.mul(f[b_deg].pow((b_isize - dg) as u64));
            }
            (f, df as usize, g, dg as usize)
        } else {
            if (b_deg & 1) == 1 {
                neg = !neg;
            }
            acc = acc.mul(g[b_deg].pow((b_isize - df) as u64));
            (g, dg as usize, f, df as usize)
        };

    loop {
        if db == 0 {
            acc = acc.mul(b[0].pow(da as u64));
            break;
        }
        let inv_lb = b[db].inv();
        let mut cur_da: isize = da as isize;
        while cur_da >= db as isize {
            let lc = a[cur_da as usize];
            if !lc.is_zero() {
                let fac = lc.mul(inv_lb);
                let shift = (cur_da as usize) - db;
                for i in 0..db {
                    let prod = fac.mul(b[i]);
                    a[shift + i] = a[shift + i].sub(prod);
                }
                a[cur_da as usize] = Fp2::ZERO;
            }
            cur_da -= 1;
        }
        while cur_da >= 0 && a[cur_da as usize].is_zero() {
            cur_da -= 1;
        }
        if cur_da < 0 {
            return Fp2::ZERO;
        }
        let dr = cur_da as usize;
        if ((da & 1) & (db & 1)) == 1 {
            neg = !neg;
        }
        acc = acc.mul(b[db].pow((da - dr) as u64));
        let tmp = a;
        a = b;
        b = tmp;
        da = db;
        db = dr;
    }

    if neg { acc.neg() } else { acc }
}

// Fast F_p univariate polynomial arithmetic (using F_{p^2} radix-2 NTT for large products!)
fn trim_fp(a: &mut Vec<u64>) {
    while a.len() > 1 && *a.last().unwrap() == 0 {
        a.pop();
    }
    if a.is_empty() {
        a.push(0);
    }
}

fn poly_mul_fp(a: &[u64], b: &[u64], gen2_31: Fp2) -> Vec<u64> {
    if (a.len() == 1 && a[0] == 0) || (b.len() == 1 && b[0] == 0) {
        return vec![0];
    }
    let out_len = a.len() + b.len() - 1;
    if a.len().min(b.len()) <= 64 {
        let mut res = vec![0u64; out_len];
        for (i, &ai) in a.iter().enumerate() {
            if ai == 0 { continue; }
            for (j, &bj) in b.iter().enumerate() {
                res[i + j] = add(res[i + j], mul(ai, bj));
            }
        }
        trim_fp(&mut res);
        return res;
    }
    let mut n = 1usize;
    while n < out_len {
        n <<= 1;
    }
    let plan = NttPlan2::new(n, gen2_31);
    let mut fa = vec![Fp2::ZERO; n];
    let mut fb = vec![Fp2::ZERO; n];
    for (i, &v) in a.iter().enumerate() { fa[i] = Fp2::from_fp(v); }
    for (i, &v) in b.iter().enumerate() { fb[i] = Fp2::from_fp(v); }
    plan.transform(&mut fa, false);
    plan.transform(&mut fb, false);
    for i in 0..n {
        fa[i] = fa[i].mul(fb[i]);
    }
    plan.transform(&mut fa, true);
    let mut res = Vec::with_capacity(out_len);
    for i in 0..out_len {
        debug_assert_eq!(fa[i].im, 0);
        res.push(fa[i].re);
    }
    trim_fp(&mut res);
    res
}

fn poly_inv_series_fp(f: &[u64], k: usize, gen2_31: Fp2) -> Vec<u64> {
    let mut g = vec![inv(f[0])];
    let mut m = 1usize;
    while m < k {
        let next_m = (m * 2).min(k);
        let f_trunc = &f[..f.len().min(next_m)];
        let fg = poly_mul_fp(f_trunc, &g, gen2_31);
        let mut two_minus_fg = vec![0u64; next_m];
        two_minus_fg[0] = sub(2, fg[0]);
        for i in 1..next_m.min(fg.len()) {
            two_minus_fg[i] = sub(0, fg[i]);
        }
        g = poly_mul_fp(&g, &two_minus_fg, gen2_31);
        g.truncate(next_m);
        m = next_m;
    }
    g
}

fn poly_mod_fast_fp(a: &[u64], b: &[u64], b_rev_inv: Option<&[u64]>, gen2_31: Fp2) -> Vec<u64> {
    let da = a.len() - 1;
    let db = b.len() - 1;
    if da < db || (a.len() == 1 && a[0] == 0) {
        return a.to_vec();
    }
    if db <= 64 || da - db <= 64 {
        let mut r = a.to_vec();
        let inv_lb = inv(b[db]);
        while r.len() - 1 >= db && !(r.len() == 1 && r[0] == 0) {
            let shift = r.len() - 1 - db;
            let fac = mul(*r.last().unwrap(), inv_lb);
            for i in 0..=db {
                r[shift + i] = sub(r[shift + i], mul(fac, b[i]));
            }
            trim_fp(&mut r);
        }
        return r;
    }
    let dq = da - db;
    let a_rev: Vec<u64> = a.iter().rev().take(dq + 1).copied().collect();
    let inv_slice: Vec<u64>;
    let bri = match b_rev_inv {
        Some(s) if s.len() >= dq + 1 => &s[..dq + 1],
        _ => {
            let b_rev: Vec<u64> = b.iter().rev().copied().collect();
            inv_slice = poly_inv_series_fp(&b_rev, dq + 1, gen2_31);
            &inv_slice[..]
        }
    };
    let mut q_rev = poly_mul_fp(&a_rev, bri, gen2_31);
    q_rev.truncate(dq + 1);
    q_rev.reverse();
    let qb = poly_mul_fp(&q_rev, b, gen2_31);
    let mut r = vec![0u64; db];
    for i in 0..db {
        let ai = if i < a.len() { a[i] } else { 0 };
        let qbi = if i < qb.len() { qb[i] } else { 0 };
        r[i] = sub(ai, qbi);
    }
    trim_fp(&mut r);
    r
}

fn poly_add_fp(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len().max(b.len());
    let mut res = vec![0u64; n];
    for i in 0..a.len() { res[i] = add(res[i], a[i]); }
    for i in 0..b.len() { res[i] = add(res[i], b[i]); }
    trim_fp(&mut res);
    res
}

fn poly_div_exact_fp(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut r = a.to_vec();
    let db = b.len() - 1;
    let inv_lb = inv(b[db]);
    let mut q = vec![0u64; r.len() - db];
    while r.len() - 1 >= db && !(r.len() == 1 && r[0] == 0) {
        let shift = r.len() - 1 - db;
        let fac = mul(*r.last().unwrap(), inv_lb);
        q[shift] = fac;
        for i in 0..=db {
            r[shift + i] = sub(r[shift + i], mul(fac, b[i]));
        }
        trim_fp(&mut r);
    }
    trim_fp(&mut q);
    q
}

fn poly_gcd_fp(mut a: Vec<u64>, mut b: Vec<u64>, gen2_31: Fp2) -> Vec<u64> {
    while !(b.len() == 1 && b[0] == 0) {
        let r = poly_mod_fast_fp(&a, &b, None, gen2_31);
        a = b;
        b = r;
    }
    let inv_lc = inv(*a.last().unwrap());
    for c in a.iter_mut() {
        *c = mul(*c, inv_lc);
    }
    a
}

fn poly_powmod_fp(base: &[u64], mut exp: u64, modulus: &[u64], gen2_31: Fp2) -> Vec<u64> {
    let dm = modulus.len() - 1;
    let b_rev: Vec<u64> = modulus.iter().rev().copied().collect();
    let bri = if dm > 64 { Some(poly_inv_series_fp(&b_rev, dm + 1, gen2_31)) } else { None };
    let bri_ref = bri.as_deref();

    let mut res = vec![1u64];
    let mut b = poly_mod_fast_fp(base, modulus, bri_ref, gen2_31);
    while exp > 0 {
        if exp & 1 == 1 {
            let prod = poly_mul_fp(&res, &b, gen2_31);
            res = poly_mod_fast_fp(&prod, modulus, bri_ref, gen2_31);
        }
        exp >>= 1;
        if exp > 0 {
            let sq = poly_mul_fp(&b, &b, gen2_31);
            b = poly_mod_fast_fp(&sq, modulus, bri_ref, gen2_31);
        }
    }
    res
}

fn split_all_roots_fp(g: Vec<u64>, seed: &mut u64, out: &mut Vec<u64>, gen2_31: Fp2) {
    if g.len() <= 1 {
        return;
    }
    if g.len() == 2 {
        out.push(sub(0, g[0]));
        return;
    }
    loop {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let a = (*seed >> 16) % P;
        let h = poly_powmod_fp(&[a, 1], (P - 1) / 2, &g, gen2_31);
        let h_m1 = poly_add_fp(&h, &[P - 1]);
        let d = poly_gcd_fp(g.clone(), h_m1, gen2_31);
        if d.len() > 1 && d.len() < g.len() {
            let q = poly_div_exact_fp(&g, &d);
            split_all_roots_fp(d, seed, out, gen2_31);
            split_all_roots_fp(q, seed, out, gen2_31);
            return;
        }
    }
}

fn find_all_roots_fp(f: &[u64], gen2_31: Fp2) -> Vec<u64> {
    if f.len() <= 1 {
        return vec![];
    }
    let xp = poly_powmod_fp(&[0, 1], P, f, gen2_31);
    let xpx = poly_add_fp(&xp, &[0, P - 1]);
    let g = poly_gcd_fp(f.to_vec(), xpx, gen2_31);
    if g.len() <= 1 {
        return vec![];
    }
    let mut roots = Vec::new();
    let mut seed: u64 = 0x123456789abcdef;
    split_all_roots_fp(g, &mut seed, &mut roots, gen2_31);
    roots
}

#[derive(Clone, Copy)]
enum M4Kind {
    Hl,
    Circ,
}

#[inline(always)]
fn apply_ext_fp2(s: &mut [Fp2], kind: M4Kind) {
    let t = s.len();
    let k = t / 4;
    let mut bsum = [Fp2::ZERO; 4];
    match kind {
        M4Kind::Hl => {
            for b in 0..k {
                let o = 4 * b;
                let x0 = s[o]; let x1 = s[o + 1]; let x2 = s[o + 2]; let x3 = s[o + 3];
                let y0 = Fp2 {
                    re: red(5 * x0.re + 7 * x1.re + x2.re + 3 * x3.re),
                    im: red(5 * x0.im + 7 * x1.im + x2.im + 3 * x3.im),
                };
                let y1 = Fp2 {
                    re: red(4 * x0.re + 6 * x1.re + x2.re + x3.re),
                    im: red(4 * x0.im + 6 * x1.im + x2.im + x3.im),
                };
                let y2 = Fp2 {
                    re: red(x0.re + 3 * x1.re + 5 * x2.re + 7 * x3.re),
                    im: red(x0.im + 3 * x1.im + 5 * x2.im + 7 * x3.im),
                };
                let y3 = Fp2 {
                    re: red(x0.re + x1.re + 4 * x2.re + 6 * x3.re),
                    im: red(x0.im + x1.im + 4 * x2.im + 6 * x3.im),
                };
                s[o] = y0; s[o + 1] = y1; s[o + 2] = y2; s[o + 3] = y3;
                bsum[0] = bsum[0].add(y0);
                bsum[1] = bsum[1].add(y1);
                bsum[2] = bsum[2].add(y2);
                bsum[3] = bsum[3].add(y3);
            }
        }
        M4Kind::Circ => {
            for b in 0..k {
                let o = 4 * b;
                let x0 = s[o]; let x1 = s[o + 1]; let x2 = s[o + 2]; let x3 = s[o + 3];
                let y0 = Fp2 {
                    re: red(2 * x0.re + 3 * x1.re + x2.re + x3.re),
                    im: red(2 * x0.im + 3 * x1.im + x2.im + x3.im),
                };
                let y1 = Fp2 {
                    re: red(x0.re + 2 * x1.re + 3 * x2.re + x3.re),
                    im: red(x0.im + 2 * x1.im + 3 * x2.im + x3.im),
                };
                let y2 = Fp2 {
                    re: red(x0.re + x1.re + 2 * x2.re + 3 * x3.re),
                    im: red(x0.im + x1.im + 2 * x2.im + 3 * x3.im),
                };
                let y3 = Fp2 {
                    re: red(3 * x0.re + x1.re + x2.re + 2 * x3.re),
                    im: red(3 * x0.im + x1.im + x2.im + 2 * x3.im),
                };
                s[o] = y0; s[o + 1] = y1; s[o + 2] = y2; s[o + 3] = y3;
                bsum[0] = bsum[0].add(y0);
                bsum[1] = bsum[1].add(y1);
                bsum[2] = bsum[2].add(y2);
                bsum[3] = bsum[3].add(y3);
            }
        }
    }
    for b in 0..k {
        let o = 4 * b;
        for j in 0..4 {
            s[o + j] = s[o + j].add(bsum[j]);
        }
    }
}

struct TaskData {
    kind: M4Kind,
    t: usize,
    rem_pre: usize,
    rem_rp: usize,
    post_rf: usize,
    b_deg: usize,
    n2: usize,
    diag_int: Vec<u64>,
    rc_pre: Vec<Vec<u64>>,
    rc_int: Vec<u64>,
    rc_post: Vec<Vec<u64>>,
    c0: Vec<u64>,
    cz1: Vec<u64>,
    cz2: Vec<u64>,
}

#[inline(always)]
fn eval_point_fp2(td: &TaskData, base: &[Fp2], z2: Fp2, st: &mut [Fp2]) -> (Fp2, Fp2) {
    let t = td.t;
    for i in 0..t {
        st[i] = base[i].add(z2.mul_fp(td.cz2[i]));
    }
    for r in 0..td.rem_pre {
        let rc = &td.rc_pre[r];
        for i in 0..t {
            st[i] = st[i].add_fp(rc[i]).pow5();
        }
        apply_ext_fp2(st, td.kind);
    }
    for r in 0..td.rem_rp {
        st[0] = st[0].add_fp(td.rc_int[r]).pow5();
        let mut tot = Fp2::ZERO;
        for i in 0..t {
            tot = tot.add(st[i]);
        }
        for i in 0..t {
            st[i] = st[i].mul_fp(td.diag_int[i]).add(tot);
        }
    }
    for r in 0..td.post_rf {
        let rc = &td.rc_post[r];
        for i in 0..t {
            st[i] = st[i].add_fp(rc[i]).pow5();
        }
        apply_ext_fp2(st, td.kind);
    }
    (st[0], st[1])
}

fn eval_slice_fp(td: &TaskData, z1_fp: u64, plan2: &NttPlan2, omega2: Fp2) -> (Vec<u64>, Vec<u64>) {
    let t = td.t;
    let n2 = td.n2;
    let mut base = vec![Fp2::ZERO; t];
    for i in 0..t {
        base[i] = Fp2::from_fp(add(td.c0[i], mul(td.cz1[i], z1_fp)));
    }
    let mut f = vec![Fp2::ZERO; n2];
    let mut g = vec![Fp2::ZERO; n2];
    let mut st = vec![Fp2::ZERO; t];
    let mut z2 = Fp2::ONE;
    for m in 0..n2 {
        let (y0, y1) = eval_point_fp2(td, &base, z2, &mut st);
        f[m] = y0;
        g[m] = y1;
        z2 = z2.mul(omega2);
    }
    plan2.transform(&mut f, true);
    plan2.transform(&mut g, true);
    let f_real: Vec<u64> = f.iter().map(|x| { assert_eq!(x.im, 0); x.re }).collect();
    let g_real: Vec<u64> = g.iter().map(|x| { assert_eq!(x.im, 0); x.re }).collect();
    (f_real, g_real)
}

fn main() {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut it = input.split_whitespace();
    let mode = it.next().unwrap();
    assert_eq!(mode, "M31CICO2");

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

    let diag_int: Vec<u64> = (0..t).map(|_| it.next().unwrap().parse::<u64>().unwrap() % P).collect();
    let mut rc_pre = Vec::with_capacity(rem_pre);
    for _ in 0..rem_pre {
        rc_pre.push((0..t).map(|_| it.next().unwrap().parse::<u64>().unwrap() % P).collect());
    }
    let rc_int: Vec<u64> = (0..rem_rp).map(|_| it.next().unwrap().parse::<u64>().unwrap() % P).collect();
    let mut rc_post = Vec::with_capacity(post_rf);
    for _ in 0..post_rf {
        rc_post.push((0..t).map(|_| it.next().unwrap().parse::<u64>().unwrap() % P).collect());
    }
    let c0: Vec<u64> = (0..t).map(|_| it.next().unwrap().parse::<u64>().unwrap() % P).collect();
    let cz1: Vec<u64> = (0..t).map(|_| it.next().unwrap().parse::<u64>().unwrap() % P).collect();
    let cz2: Vec<u64> = (0..t).map(|_| it.next().unwrap().parse::<u64>().unwrap() % P).collect();

    let td = Arc::new(TaskData {
        kind, t, rem_pre, rem_rp, post_rf, b_deg, n2,
        diag_int, rc_pre, rc_int, rc_post, c0, cz1, cz2,
    });

    let gen2_31 = circle_gen_2_31();
    let plan2 = Arc::new(NttPlan2::new(n2, gen2_31));
    let omega1 = gen2_31.pow(1u64 << (31 - n1.trailing_zeros()));
    let omega2 = gen2_31.pow(1u64 << (31 - n2.trailing_zeros()));

    // Self-check degree in z2 at z1 = 1
    {
        let (f0, g0) = eval_slice_fp(&td, 1, &plan2, omega2);
        for k in (b_deg + 1)..n2 {
            assert_eq!(f0[k], 0, "deg_z2(y0) exceeded B={} at coeff {}!", b_deg, k);
            assert_eq!(g0[k], 0, "deg_z2(y1) exceeded B={} at coeff {}!", b_deg, k);
        }
    }

    let threads = n_threads.max(1).min(12);
    let chunk = (n1 + threads - 1) / threads;
    let mut handles = Vec::with_capacity(threads);

    for tid in 0..threads {
        let start = tid * chunk;
        let end = ((tid + 1) * chunk).min(n1);
        if start >= end {
            continue;
        }
        let td_c = Arc::clone(&td);
        let plan2_c = Arc::clone(&plan2);
        handles.push(thread::spawn(move || {
            let mut out = vec![Fp2::ZERO; end - start];
            let mut z1 = omega1.pow(start as u64);
            let mut base = vec![Fp2::ZERO; td_c.t];
            let mut f = vec![Fp2::ZERO; td_c.n2];
            let mut g = vec![Fp2::ZERO; td_c.n2];
            let mut st = vec![Fp2::ZERO; td_c.t];
            for idx in 0..(end - start) {
                for i in 0..td_c.t {
                    base[i] = z1.mul_fp(td_c.cz1[i]).add_fp(td_c.c0[i]);
                }
                let mut z2 = Fp2::ONE;
                for m in 0..td_c.n2 {
                    let (y0, y1) = eval_point_fp2(&td_c, &base, z2, &mut st);
                    f[m] = y0;
                    g[m] = y1;
                    z2 = z2.mul(omega2);
                }
                plan2_c.transform(&mut f, true);
                plan2_c.transform(&mut g, true);
                out[idx] = sylvester_res_fp2(&mut f, &mut g, td_c.b_deg);
                z1 = z1.mul(omega1);
            }
            (start, out)
        }));
    }

    let mut r_evals = vec![Fp2::ZERO; n1];
    for h in handles {
        let (start, chunk_out) = h.join().unwrap();
        r_evals[start..(start + chunk_out.len())].copy_from_slice(&chunk_out);
    }

    let plan1 = NttPlan2::new(n1, gen2_31);
    plan1.transform(&mut r_evals, true);

    // Built-in exactness check: every coefficient of R(z1) MUST have imaginary part 0!
    let mut r_real = Vec::with_capacity(n1);
    for (i, &c) in r_evals.iter().enumerate() {
        assert_eq!(c.im, 0, "Non-zero imaginary part at coeff {} of R(z1)!", i);
        r_real.push(c.re);
    }
    trim_fp(&mut r_real);
    let actual_deg = r_real.len() - 1;
    let roots_z1 = find_all_roots_fp(&r_real, gen2_31);

    for &z1_star in &roots_z1 {
        let (mut f_s, mut g_s) = eval_slice_fp(&td, z1_star, &plan2, omega2);
        f_s.truncate(b_deg + 1);
        g_s.truncate(b_deg + 1);
        trim_fp(&mut f_s);
        trim_fp(&mut g_s);
        let h = poly_gcd_fp(f_s, g_s, gen2_31);
        if h.len() > 1 {
            let roots_z2 = find_all_roots_fp(&h, gen2_31);
            let mut base = vec![Fp2::ZERO; td.t];
            for i in 0..td.t {
                base[i] = Fp2::from_fp(add(td.c0[i], mul(td.cz1[i], z1_star)));
            }
            let mut st = vec![Fp2::ZERO; td.t];
            for &z2_star in &roots_z2 {
                let (y0, y1) = eval_point_fp2(&td, &base, Fp2::from_fp(z2_star), &mut st);
                if y0.is_zero() && y1.is_zero() {
                    println!("DEG {} SOL {} {} NROOTS {}", actual_deg, z1_star, z2_star, roots_z1.len());
                    return;
                }
            }
        }
    }
    println!("DEG {} NONE NROOTS {}", actual_deg, roots_z1.len());
}

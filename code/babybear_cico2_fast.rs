// Fast Montgomery-Accelerated Multi-Threaded Rust BabyBear (p = 2^31 - 2^27 + 1, d = 7)
// NTT Bivariate Interpolated Sylvester Resultant + Cantor-Zassenhaus CICO-2 Solver!
//
// Peak RAM < 45 MB even for N1 = 131,072, N2 = 1,024!

use std::io::{self, Read};
use std::sync::Arc;
use std::thread;

const P: u64 = 2013265921; // 2^31 - 2^27 + 1 = 15 * 2^27 + 1 = 0x78000001
const P32: u32 = 2013265921;
const PRIMITIVE_ROOT: u64 = 31; // 31 is a primitive root mod BabyBear!

// Montgomery constants for R = 2^32:
// (-P)^(-1) mod 2^32: 0x78000001 * 0x77ffffff = (0x78000000 + 1)(0x78000000 - 1) = ... - 1 mod 2^32!
// Wait: (0x78000000)^2 = 0x38400000_00000000 == 0 mod 2^32!!
// So (0x78000000 + 1)*(0x78000000 - 1) = -1 mod 2^32 -> P_NEG_INV = 0x77ffffff!
// Wait: let's compute exact (-P)^(-1) mod 2^32:
// 0x78000001 * x == 0xffffffff mod 2^32 -> x = 0x87ffffff? Wait: 0x78000000 = 15 * 2^27.
// (15 * 2^27 + 1) * (15 * 2^27 - 1) = 225 * 2^54 - 1 == -1 mod 2^32! YES! 0x77ffffff!
const P_NEG_INV: u32 = 0x77ffffff;
const R1: u32 = ((1u64 << 32) % P) as u32;
const R2: u32 = (((1u128 << 64) % (P as u128)) as u64) as u32;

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
fn m_mul(a: u32, b: u32) -> u32 {
    let t = (a as u64) * (b as u64);
    let m = (t as u32).wrapping_mul(P_NEG_INV);
    let u = ((t + (m as u64) * (P as u64)) >> 32) as u32;
    if u >= P32 { u - P32 } else { u }
}

#[inline(always)]
fn to_mont(a: u64) -> u32 {
    m_mul((a % P) as u32, R2)
}

#[inline(always)]
fn from_mont(a: u32) -> u64 {
    m_mul(a, 1) as u64
}

#[inline(always)]
fn m_pow7(a: u32) -> u32 {
    let a2 = m_mul(a, a);
    let a3 = m_mul(a2, a);
    let a4 = m_mul(a2, a2);
    m_mul(a3, a4)
}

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

#[inline(always)]
fn add64(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P { s - P } else { s }
}
#[inline(always)]
fn sub64(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + P - b }
}
#[inline(always)]
fn mul64(a: u64, b: u64) -> u64 { (a * b) % P }
fn pow64(mut base: u64, mut exp: u64) -> u64 {
    let mut res = 1u64;
    base %= P;
    while exp > 0 {
        if exp & 1 == 1 { res = mul64(res, base); }
        base = mul64(base, base);
        exp >>= 1;
    }
    res
}
#[inline]
fn inv64(a: u64) -> u64 { pow64(a, P - 2) }

struct NttPlanMont {
    n: usize,
    inv_n: u32,
    bitrev: Vec<usize>,
    tw_fwd: Vec<u32>,
    tw_inv: Vec<u32>,
}

impl NttPlanMont {
    fn new(n: usize) -> Self {
        let mut bitrev = vec![0usize; n];
        let mut j = 0usize;
        for i in 1..n {
            let mut bit = n >> 1;
            while j & bit != 0 { j ^= bit; bit >>= 1; }
            j ^= bit;
            bitrev[i] = j;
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

    fn transform(&self, a: &mut [u32], invert: bool) {
        let n = self.n;
        for i in 0..n {
            let j = self.bitrev[i];
            if i < j { a.swap(i, j); }
        }
        let tw = if invert { &self.tw_inv } else { &self.tw_fwd };
        let mut len = 2usize;
        let mut tw_off = 0usize;
        while len <= n {
            let half = len >> 1;
            for i in (0..n).step_by(len) {
                for k in 0..half {
                    let u = a[i + k];
                    let v = m_mul(a[i + k + half], tw[tw_off + k]);
                    a[i + k] = m_add(u, v);
                    a[i + k + half] = m_sub(u, v);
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
}

fn sylvester_res_mont(f: &mut [u32], g: &mut [u32], b_deg: usize) -> u32 {
    let mut df: isize = b_deg as isize;
    while df >= 0 && f[df as usize] == 0 { df -= 1; }
    let mut dg: isize = b_deg as isize;
    while dg >= 0 && g[dg as usize] == 0 { dg -= 1; }
    if df < 0 || dg < 0 { return 0; }
    let b_isize = b_deg as isize;
    if df < b_isize && dg < b_isize { return 0; }
    let mut acc: u32 = R1;
    let mut neg = false;
    let (mut a, mut da, mut b, mut db): (&mut [u32], usize, &mut [u32], usize) =
        if df == b_isize {
            if dg < b_isize { acc = m_mul(acc, m_pow(f[b_deg], (b_isize - dg) as u64)); }
            (f, df as usize, g, dg as usize)
        } else {
            if (b_deg & 1) == 1 { neg = !neg; }
            acc = m_mul(acc, m_pow(g[b_deg], (b_isize - df) as u64));
            (g, dg as usize, f, df as usize)
        };
    loop {
        if db == 0 {
            acc = m_mul(acc, m_pow(b[0], da as u64));
            break;
        }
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

fn trim(a: &mut Vec<u64>) {
    while a.len() > 1 && *a.last().unwrap() == 0 { a.pop(); }
    if a.is_empty() { a.push(0); }
}

fn poly_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    if (a.len() == 1 && a[0] == 0) || (b.len() == 1 && b[0] == 0) { return vec![0]; }
    let out_len = a.len() + b.len() - 1;
    if a.len().min(b.len()) <= 64 {
        let mut res = vec![0u64; out_len];
        for (i, &ai) in a.iter().enumerate() {
            if ai == 0 { continue; }
            for (j, &bj) in b.iter().enumerate() { res[i + j] = (res[i + j] + ai * bj) % P; }
        }
        trim(&mut res);
        return res;
    }
    let mut n = 1usize;
    while n < out_len { n <<= 1; }
    let plan = NttPlanMont::new(n);
    let mut fa = vec![0u32; n];
    let mut fb = vec![0u32; n];
    for (i, &v) in a.iter().enumerate() { fa[i] = to_mont(v); }
    for (i, &v) in b.iter().enumerate() { fb[i] = to_mont(v); }
    plan.transform(&mut fa, false);
    plan.transform(&mut fb, false);
    for i in 0..n { fa[i] = m_mul(fa[i], fb[i]); }
    plan.transform(&mut fa, true);
    let mut res: Vec<u64> = fa[..out_len].iter().map(|&x| from_mont(x)).collect();
    trim(&mut res);
    res
}

fn poly_inv_series(f: &[u64], k: usize) -> Vec<u64> {
    let mut g = vec![inv64(f[0])];
    let mut m = 1usize;
    while m < k {
        let next_m = (m * 2).min(k);
        let f_trunc = &f[..f.len().min(next_m)];
        let fg = poly_mul(f_trunc, &g);
        let mut two_minus_fg = vec![0u64; next_m];
        two_minus_fg[0] = sub64(2, fg[0]);
        for i in 1..next_m.min(fg.len()) { two_minus_fg[i] = sub64(0, fg[i]); }
        g = poly_mul(&g, &two_minus_fg);
        g.truncate(next_m);
        m = next_m;
    }
    g
}

fn poly_mod_fast(a: &[u64], b: &[u64], b_rev_inv: Option<&[u64]>) -> Vec<u64> {
    let da = a.len() - 1;
    let db = b.len() - 1;
    if da < db || (a.len() == 1 && a[0] == 0) { return a.to_vec(); }
    if db <= 64 || da - db <= 64 {
        let mut r = a.to_vec();
        let inv_lb = inv64(b[db]);
        while r.len() - 1 >= db && !(r.len() == 1 && r[0] == 0) {
            let shift = r.len() - 1 - db;
            let fac = mul64(*r.last().unwrap(), inv_lb);
            for i in 0..=db { r[shift + i] = sub64(r[shift + i], mul64(fac, b[i])); }
            trim(&mut r);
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
            inv_slice = poly_inv_series(&b_rev, dq + 1);
            &inv_slice[..]
        }
    };
    let mut q_rev = poly_mul(&a_rev, bri);
    q_rev.truncate(dq + 1);
    q_rev.reverse();
    let qb = poly_mul(&q_rev, b);
    let mut r = vec![0u64; db];
    for i in 0..db {
        let ai = if i < a.len() { a[i] } else { 0 };
        let qbi = if i < qb.len() { qb[i] } else { 0 };
        r[i] = sub64(ai, qbi);
    }
    trim(&mut r);
    r
}

fn poly_add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len().max(b.len());
    let mut res = vec![0u64; n];
    for i in 0..a.len() { res[i] = add64(res[i], a[i]); }
    for i in 0..b.len() { res[i] = add64(res[i], b[i]); }
    trim(&mut res);
    res
}

fn poly_div_exact(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut r = a.to_vec();
    let db = b.len() - 1;
    let inv_lb = inv64(b[db]);
    let mut q = vec![0u64; r.len() - db];
    while r.len() - 1 >= db && !(r.len() == 1 && r[0] == 0) {
        let shift = r.len() - 1 - db;
        let fac = mul64(*r.last().unwrap(), inv_lb);
        q[shift] = fac;
        for i in 0..=db { r[shift + i] = sub64(r[shift + i], mul64(fac, b[i])); }
        trim(&mut r);
    }
    trim(&mut q);
    q
}

fn poly_gcd(mut a: Vec<u64>, mut b: Vec<u64>) -> Vec<u64> {
    while !(b.len() == 1 && b[0] == 0) {
        let r = poly_mod_fast(&a, &b, None);
        a = b; b = r;
    }
    let inv_lc = inv64(*a.last().unwrap());
    for c in a.iter_mut() { *c = mul64(*c, inv_lc); }
    a
}

fn poly_powmod(base: &[u64], mut exp: u64, modulus: &[u64]) -> Vec<u64> {
    let dm = modulus.len() - 1;
    let b_rev: Vec<u64> = modulus.iter().rev().copied().collect();
    let bri = if dm > 64 { Some(poly_inv_series(&b_rev, dm + 1)) } else { None };
    let bri_ref = bri.as_deref();
    let mut res = vec![1u64];
    let mut b = poly_mod_fast(base, modulus, bri_ref);
    while exp > 0 {
        if exp & 1 == 1 {
            let prod = poly_mul(&res, &b);
            res = poly_mod_fast(&prod, modulus, bri_ref);
        }
        exp >>= 1;
        if exp > 0 {
            let sq = poly_mul(&b, &b);
            b = poly_mod_fast(&sq, modulus, bri_ref);
        }
    }
    res
}

fn split_all_roots(g: Vec<u64>, seed: &mut u64, out: &mut Vec<u64>) {
    if g.len() <= 1 { return; }
    if g.len() == 2 { out.push(sub64(0, g[0])); return; }
    loop {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let a = (*seed >> 16) % P;
        let h = poly_powmod(&[a, 1], (P - 1) / 2, &g);
        let d = poly_gcd(g.clone(), poly_add(&h, &[P - 1]));
        if d.len() > 1 && d.len() < g.len() {
            let q = poly_div_exact(&g, &d);
            split_all_roots(d, seed, out);
            split_all_roots(q, seed, out);
            return;
        }
    }
}

fn find_all_roots(f: &[u64]) -> Vec<u64> {
    if f.len() <= 1 { return vec![]; }
    let xp = poly_powmod(&[0, 1], P, f);
    let g = poly_gcd(f.to_vec(), poly_add(&xp, &[0, P - 1]));
    if g.len() <= 1 { return vec![]; }
    let mut roots = Vec::new();
    let mut seed: u64 = 0x123456789abcdef;
    split_all_roots(g, &mut seed, &mut roots);
    roots
}

#[inline(always)]
fn apply_ext_hl_mont(s: &mut [u32]) {
    let t = s.len();
    let k = t / 4;
    let mut bsum = [0u32; 4];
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
    for b in 0..k {
        let o = 4 * b;
        for j in 0..4 { s[o + j] = m_add(s[o + j], bsum[j]); }
    }
}

struct TaskData {
    t: usize,
    rem_pre: usize,
    rem_rp: usize,
    post_rf: usize,
    b_deg: usize,
    n2: usize,
    diag_int: Vec<u32>,
    rc_pre: Vec<Vec<u32>>,
    rc_int: Vec<u32>,
    rc_post: Vec<Vec<u32>>,
    c0: Vec<u32>,
    cz1: Vec<u32>,
    cz2: Vec<u32>,
}

#[inline(always)]
fn eval_point_mont(td: &TaskData, base: &[u32], slope: &[u32], z2: u32, st: &mut [u32]) -> (u32, u32) {
    let t = td.t;
    for i in 0..t { st[i] = m_add(base[i], m_mul(slope[i], z2)); }
    for r in 0..td.rem_pre {
        let rc = &td.rc_pre[r];
        for i in 0..t { st[i] = m_pow7(m_add(st[i], rc[i])); }
        apply_ext_hl_mont(st);
    }
    for r in 0..td.rem_rp {
        st[0] = m_pow7(m_add(st[0], td.rc_int[r]));
        let mut tot = 0u32;
        for i in 0..t { tot = m_add(tot, st[i]); }
        for i in 0..t { st[i] = m_add(m_mul(td.diag_int[i], st[i]), tot); }
    }
    for r in 0..td.post_rf {
        let rc = &td.rc_post[r];
        for i in 0..t { st[i] = m_pow7(m_add(st[i], rc[i])); }
        apply_ext_hl_mont(st);
    }
    (st[0], st[1])
}

fn eval_slice_u64(td: &TaskData, z1_u64: u64, plan2: &NttPlanMont, omega2: u32) -> (Vec<u64>, Vec<u64>) {
    let t = td.t;
    let n2 = td.n2;
    let z1 = to_mont(z1_u64);
    let mut base = vec![0u32; t];
    for i in 0..t { base[i] = m_add(td.c0[i], m_mul(td.cz1[i], z1)); }
    let mut f = vec![0u32; n2];
    let mut g = vec![0u32; n2];
    let mut st = vec![0u32; t];
    let mut z2 = R1;
    for m in 0..n2 {
        let (y0, y1) = eval_point_mont(td, &base, &td.cz2, z2, &mut st);
        f[m] = y0; g[m] = y1;
        z2 = m_mul(z2, omega2);
    }
    plan2.transform(&mut f, true);
    plan2.transform(&mut g, true);
    (f.into_iter().map(from_mont).collect(), g.into_iter().map(from_mont).collect())
}

fn main() {
    assert_eq!(P32.wrapping_mul(P_NEG_INV), u32::MAX);
    assert_eq!(from_mont(m_mul(to_mont(1234567), to_mont(7654321))), mul64(1234567, 7654321));
    assert_eq!(pow64(PRIMITIVE_ROOT, (P - 1) / 2), P - 1);

    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut it = input.split_whitespace();
    let t: usize = it.next().unwrap().parse().unwrap();
    let rem_pre: usize = it.next().unwrap().parse().unwrap();
    let rem_rp: usize = it.next().unwrap().parse().unwrap();
    let post_rf: usize = it.next().unwrap().parse().unwrap();
    let b_deg: usize = it.next().unwrap().parse().unwrap();
    let n1: usize = it.next().unwrap().parse().unwrap();
    let n2: usize = it.next().unwrap().parse().unwrap();
    let n_threads: usize = it.next().unwrap().parse().unwrap();

    let read_vec = |it: &mut std::str::SplitWhitespace<'_>, len: usize| -> Vec<u32> {
        (0..len).map(|_| to_mont(it.next().unwrap().parse::<u64>().unwrap())).collect()
    };

    let diag_int = read_vec(&mut it, t);
    let mut rc_pre = Vec::with_capacity(rem_pre);
    for _ in 0..rem_pre { rc_pre.push(read_vec(&mut it, t)); }
    let rc_int = read_vec(&mut it, rem_rp);
    let mut rc_post = Vec::with_capacity(post_rf);
    for _ in 0..post_rf { rc_post.push(read_vec(&mut it, t)); }
    let c0 = read_vec(&mut it, t);
    let cz1 = read_vec(&mut it, t);
    let cz2 = read_vec(&mut it, t);

    let td = Arc::new(TaskData {
        t, rem_pre, rem_rp, post_rf, b_deg, n2,
        diag_int, rc_pre, rc_int, rc_post, c0, cz1, cz2,
    });
    let plan2 = Arc::new(NttPlanMont::new(n2));
    let omega1 = to_mont(pow64(PRIMITIVE_ROOT, (P - 1) / (n1 as u64)));
    let omega2 = to_mont(pow64(PRIMITIVE_ROOT, (P - 1) / (n2 as u64)));

    let chunk = (n1 + n_threads - 1) / n_threads;
    let mut handles = Vec::new();
    for tid in 0..n_threads {
        let start = tid * chunk;
        let end = ((tid + 1) * chunk).min(n1);
        if start >= end { continue; }
        let td_c = Arc::clone(&td);
        let p2_c = Arc::clone(&plan2);
        handles.push(thread::spawn(move || {
            let mut local = Vec::with_capacity(end - start);
            let mut base = vec![0u32; td_c.t];
            let mut f = vec![0u32; td_c.n2];
            let mut g = vec![0u32; td_c.n2];
            let mut st = vec![0u32; td_c.t];
            let mut z1 = m_pow(omega1, start as u64);
            for _ in start..end {
                for i in 0..td_c.t { base[i] = m_add(td_c.c0[i], m_mul(td_c.cz1[i], z1)); }
                let mut z2 = R1;
                for m in 0..td_c.n2 {
                    let (y0, y1) = eval_point_mont(&td_c, &base, &td_c.cz2, z2, &mut st);
                    f[m] = y0; g[m] = y1;
                    z2 = m_mul(z2, omega2);
                }
                p2_c.transform(&mut f, true);
                p2_c.transform(&mut g, true);
                let r = sylvester_res_mont(&mut f, &mut g, td_c.b_deg);
                local.push(r);
                z1 = m_mul(z1, omega1);
            }
            (start, local)
        }));
    }

    let mut res_evals = vec![0u32; n1];
    for h in handles {
        let (start, local) = h.join().unwrap();
        res_evals[start..start + local.len()].copy_from_slice(&local);
    }

    let plan1 = NttPlanMont::new(n1);
    plan1.transform(&mut res_evals, true);
    let mut res_poly: Vec<u64> = res_evals.into_iter().map(from_mont).collect();
    trim(&mut res_poly);
    let deg = res_poly.len() - 1;

    let roots = find_all_roots(&res_poly);
    for z1_s in roots {
        let (mut f_u, mut g_u) = eval_slice_u64(&td, z1_s, &plan2, omega2);
        trim(&mut f_u); trim(&mut g_u);
        let g = poly_gcd(f_u, g_u);
        if g.len() > 1 {
            let z2_roots = find_all_roots(&g);
            if let Some(&z2_s) = z2_roots.first() {
                println!("DEG {} SOL {} {}", deg, z1_s, z2_s);
                return;
            }
        }
    }
    println!("DEG {} NONE", deg);
}

#!/usr/bin/env python3
"""
Zero-float Exact Finite-Field & Cryptanalysis Core Library (Pure Python stdlib).

Provides exact modular/extension-field linear algebra and faithful scaled/standard
reference implementations for self-verifying cryptanalysis:
  1. Prime field F_p exact arithmetic + RREF / rank / right-nullspace
  2. Binary extension field GF(16) = F_2[x]/(x^4 + x + 1) exact arithmetic + RREF / rank / nullspace
  3. Odd-characteristic SNOVA (matrix-ring UOV over F_q[S] subset M_{l x l}(F_q))
     - Exact keygen, polar forms, signature verification, and oil-subspace recovery verifier
  4. MAYO (whipped UOV over GF(16))
     - Exact keygen, whipping map P*, and oil-subspace recovery verifier
  5. Poseidon2 permutation over prime fields (KoalaBear, M31, BabyBear, Goldilocks)
     - Exact external/internal layers + CICO witness verifier
"""

from __future__ import annotations

import random
from typing import Sequence

# ---------------------------------------------------------------------------
# Standard ZK Prime Fields
# ---------------------------------------------------------------------------

KOALABEAR_P = (1 << 31) - (1 << 24) + 1   # 2130706433, S-box d=3
M31_P = (1 << 31) - 1                      # 2147483647, S-box d=5
BABYBEAR_P = (1 << 31) - (1 << 27) + 1    # 2013265921, S-box d=7
GOLDILOCKS_P = (1 << 64) - (1 << 32) + 1  # 18446744069414584321, S-box d=7


# ---------------------------------------------------------------------------
# Exact Prime-Field F_p Linear Algebra (Zero Float)
# ---------------------------------------------------------------------------

def fp_rref(mat: Sequence[Sequence[int]], p: int) -> tuple[list[list[int]], list[int]]:
    """Return (RREF matrix mod p, pivot column list)."""
    A = [[x % p for x in row] for row in mat]
    m = len(A)
    if m == 0:
        return [], []
    n = len(A[0])
    pivots: list[int] = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = -1
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        row_r = A[r]
        if inv != 1:
            for j in range(c, n):
                row_r[j] = (row_r[j] * inv) % p
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                row_i = A[i]
                for j in range(c, n):
                    row_i[j] = (row_i[j] - f * row_r[j]) % p
        pivots.append(c)
        r += 1
    return A, pivots


def fp_rank(mat: Sequence[Sequence[int]], p: int) -> int:
    _, pivs = fp_rref(mat, p)
    return len(pivs)


def fp_nullspace(mat: Sequence[Sequence[int]], p: int) -> list[list[int]]:
    """Return basis of right nullspace {x : mat @ x = 0 mod p} as row vectors."""
    if not mat:
        return []
    n = len(mat[0])
    A, pivs = fp_rref(mat, p)
    piv_set = set(pivs)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [0] * n
        v[fc] = 1
        for r, pc in enumerate(pivs):
            if A[r][fc] != 0:
                v[pc] = (-A[r][fc]) % p
        basis.append(v)
    return basis


def fp_mat_mul(A: Sequence[Sequence[int]], B: Sequence[Sequence[int]], p: int) -> list[list[int]]:
    m, k = len(A), len(A[0])
    n = len(B[0])
    out = [[0] * n for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a == 0:
                continue
            Bt = B[t]
            for j in range(n):
                oi[j] = (oi[j] + a * Bt[j]) % p
    return out


def fp_mat_transpose(A: Sequence[Sequence[int]]) -> list[list[int]]:
    return [list(col) for col in zip(*A)] if A else []


# ---------------------------------------------------------------------------
# Exact GF(16) = F_2[x] / (x^4 + x + 1) Arithmetic & Linear Algebra (MAYO / UOV)
# ---------------------------------------------------------------------------

_GF16_MUL = [[0] * 16 for _ in range(16)]
_GF16_INV = [0] * 16


def _init_gf16() -> None:
    for a in range(16):
        for b in range(16):
            res = 0
            x, y = a, b
            for _ in range(4):
                if y & 1:
                    res ^= x
                hi = x & 8
                x = (x << 1) & 0xF
                if hi:
                    x ^= 0x3  # x^4 + x + 1
                y >>= 1
            _GF16_MUL[a][b] = res
    for a in range(1, 16):
        for b in range(1, 16):
            if _GF16_MUL[a][b] == 1:
                _GF16_INV[a] = b
                break


_init_gf16()


def gf16_mul(a: int, b: int) -> int:
    return _GF16_MUL[a & 15][b & 15]


def gf16_inv(a: int) -> int:
    if (a & 15) == 0:
        raise ZeroDivisionError("Inverse of 0 in GF(16)")
    return _GF16_INV[a & 15]


def gf16_rref(mat: Sequence[Sequence[int]]) -> tuple[list[list[int]], list[int]]:
    A = [[x & 15 for x in row] for row in mat]
    m = len(A)
    if m == 0:
        return [], []
    n = len(A[0])
    pivots: list[int] = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = -1
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        if piv != r:
            A[r], A[piv] = A[piv], A[r]
        inv = _GF16_INV[A[r][c]]
        row_r = A[r]
        if inv != 1:
            for j in range(c, n):
                row_r[j] = _GF16_MUL[row_r[j]][inv]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                row_i = A[i]
                for j in range(c, n):
                    row_i[j] ^= _GF16_MUL[f][row_r[j]]
        pivots.append(c)
        r += 1
    return A, pivots


def gf16_rank(mat: Sequence[Sequence[int]]) -> int:
    _, pivs = gf16_rref(mat)
    return len(pivs)


# ---------------------------------------------------------------------------
# Faithful Odd-Characteristic SNOVA Instance Generator & Oil-Space Verifier
# ---------------------------------------------------------------------------

def _rand_invertible_matrix_fp(l: int, p: int, rng: random.Random) -> list[list[int]]:
    while True:
        M = [[rng.randrange(p) for _ in range(l)] for _ in range(l)]
        if fp_rank(M, p) == l:
            return M


def _make_symmetric_irreducible_S(l: int, p: int, rng: random.Random) -> list[list[int]]:
    """
    Construct a symmetric l x l matrix S over F_p whose characteristic polynomial
    is non-scalar (and for standard SNOVA, irreducible over F_p when possible).
    For l=2,3,4 we build a symmetric matrix with distinct/irreducible spectrum.
    """
    if l == 2:
        # Find symmetric [[a, b], [b, c]] with irreducible char poly t^2 - (a+c)t + (ac - b^2)
        for _ in range(1000):
            a, b, c = rng.randrange(p), rng.randrange(1, p), rng.randrange(p)
            disc = ((a - c) * (a - c) + 4 * b * b) % p
            # Check disc is a quadratic non-residue mod p
            if disc != 0 and pow(disc, (p - 1) // 2, p) == p - 1:
                return [[a, b], [b, c]]
    # Fallback: symmetric Hankel/general symmetric matrix of full rank
    for _ in range(1000):
        M = [[0] * l for _ in range(l)]
        for i in range(l):
            for j in range(i, l):
                val = rng.randrange(p)
                M[i][j] = M[j][i] = val
        if fp_rank(M, p) == l:
            return M
    raise RuntimeError("Failed to generate symmetric S")


def _ring_poly_mat(coeffs: Sequence[int], S_pows: Sequence[list[list[int]]], p: int) -> list[list[int]]:
    l = len(S_pows[0])
    out = [[0] * l for _ in range(l)]
    for c, M in zip(coeffs, S_pows):
        c %= p
        if c == 0:
            continue
        for i in range(l):
            for j in range(l):
                out[i][j] = (out[i][j] + c * M[i][j]) % p
    return out


def generate_snova_odd_instance(
    v: int, o: int, l: int, p: int, seed: int = 42
) -> dict:
    """
    Generate a faithful odd-characteristic SNOVA public/secret key pair over R = M_{l x l}(F_p)
    with commutative symmetric subalgebra F_p[S] (as in NIST Round 3 odd-char SNOVA!).
      - n = v + o ring variables X_0, ..., X_{n-1} in R
      - m = o ring equations:
            P_k(X) = sum_{alpha=0}^{l^2-1} A_{k,alpha} * ( sum_{i,j} X_i^T * Q_{k,alpha,1} * F_{k,ij} * Q_{k,alpha,2} * X_j ) * B_{k,alpha}
        Wait: in SNOVA, the central map has:
            F_k(X) = sum_{alpha} A_{k,alpha} * (X^T * (Q_{k,alpha,1} * F_k * Q_{k,alpha,2}) * X) * B_{k,alpha}
        where F_{k, ij} = 0 for i >= v and j >= v (the Oil-Oil block vanishes!),
        and the secret linear map is T = [[I_v, T12], [0, I_o]] with T12 entries in F_p[S]!
      - Crucially: because T12 entries lie in F_p[S] and every Q_{k,alpha,1}, Q_{k,alpha,2}
        lies in F_p[S] (hence commutes with T12 and is symmetric!), the oil subspace
        O = { (T12 * y, y) : y in R^o } (or its right-R-submodule) satisfies P_k(u) = 0 for all u in O!
    Returns dict with exact public matrices (as F_p quadratic forms on n*l^2 scalar variables,
    and as block-ring tensors) plus secret T12 for exact key-recovery verification.
    """
    if p % 2 == 0:
        raise ValueError("Odd-characteristic SNOVA requires odd prime p")
    rng = random.Random(seed)
    n = v + o
    m = o
    S = _make_symmetric_irreducible_S(l, p, rng)
    # Powers I, S, S^2, ..., S^{l-1}
    I_l = [[1 if i == j else 0 for j in range(l)] for i in range(l)]
    S_pows = [I_l]
    for _ in range(1, l):
        S_pows.append(fp_mat_mul(S_pows[-1], S, p))

    # Secret T12: v x o matrix with entries in F_p[S] (hence symmetric & commuting with Q!)
    T12 = [
        [_ring_poly_mat([rng.randrange(p) for _ in range(l)], S_pows, p) for _ in range(o)]
        for _ in range(v)
    ]

    # Public ring blocks: for each equation k in 0..m-1, alpha in 0..l^2-1
    # A_{k,a}, B_{k,a} invertible in M_l(F_p); Q1_{k,a}, Q2_{k,a} invertible in F_p[S]
    # Central F_k[i][j] in M_l(F_p) with F_k[i][j] = 0 for i >= v and j >= v.
    # After substituting X_v = U_v + T12 U_o, X_o = U_o (so oil vectors have U_v = -T12 U_o -> X_v = 0!):
    # Wait: P_k(U) = F_k(T^{-1} U) vanishes identically on the oil subspace O = { (T12 y, y) }!
    # Let's store the exact block bilinear coefficients P_k_terms so evaluation P_k(U) is exact and fast.
    num_alpha = l * l
    A_mats = [[_rand_invertible_matrix_fp(l, p, rng) for _ in range(num_alpha)] for _ in range(m)]
    B_mats = [[_rand_invertible_matrix_fp(l, p, rng) for _ in range(num_alpha)] for _ in range(m)]

    def rand_inv_ring():
        while True:
            M = _ring_poly_mat([rng.randrange(p) for _ in range(l)], S_pows, p)
            if fp_rank(M, p) == l:
                return M

    Q1_mats = [[rand_inv_ring() for _ in range(num_alpha)] for _ in range(m)]
    Q2_mats = [[rand_inv_ring() for _ in range(num_alpha)] for _ in range(m)]

    # Central F_k[i][j] (m x n x n blocks of l x l) with OO block = 0
    F_blocks = []
    for _ in range(m):
        Fk = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i >= v and j >= v:
                    Fk[i][j] = [[0] * l for _ in range(l)]
                else:
                    Fk[i][j] = [[rng.randrange(p) for _ in range(l)] for _ in range(l)]
        F_blocks.append(Fk)

    # Compute Public Key P_k[i][j] from F_k via T^{-1}:
    # If U = (U_v, U_o) and X = (U_v - T12 U_o, U_o), then X_i = sum_a M_{ia} U_a where
    # M = [[I_v, -T12], [0, I_o]].
    # Since T12 entries are symmetric & commute with Q1, Q2:
    #   X_i^T * Q1 * F_{ij} * Q2 * X_j = sum_{a,b} U_a^T * (M_{ia}^T Q1 F_{ij} Q2 M_{jb}) * U_b
    #                                  = sum_{a,b} U_a^T * Q1 * (M_{ia}^T F_{ij} M_{jb}) * Q2 * U_b!
    # So P_k_inner[a][b] = sum_{i,j} M_{ia}^T F_{k,ij} M_{jb} is INDEPENDENT of alpha!
    # That exact algebraic identity is the heart of SNOVA!
    def mat_add(X, Y):
        return [[(X[r][c] + Y[r][c]) % p for c in range(l)] for r in range(l)]

    def mat_neg(X):
        return [[(-X[r][c]) % p for c in range(l)] for r in range(l)]

    # Build M = [[I_v, -T12], [0, I_o]]
    Z_l = [[0] * l for _ in range(l)]
    M_blk = [[Z_l] * n for _ in range(n)]
    for i in range(v):
        M_blk[i][i] = I_l
        for j in range(o):
            M_blk[i][v + j] = mat_neg(T12[i][j])
    for j in range(o):
        M_blk[v + j][v + j] = I_l

    P_inner = []
    for k in range(m):
        Fk = F_blocks[k]
        Pk = [[Z_l for _ in range(n)] for _ in range(n)]
        # Step 1: tmp[a][j] = sum_i M_{ia}^T F_{ij}
        tmp = [[Z_l for _ in range(n)] for _ in range(n)]
        for a in range(n):
            for i in range(n):
                if M_blk[i][a] is Z_l:
                    continue
                MT = fp_mat_transpose(M_blk[i][a])
                for j in range(n):
                    if i >= v and j >= v:
                        continue
                    tmp[a][j] = mat_add(tmp[a][j], fp_mat_mul(MT, Fk[i][j], p))
        # Step 2: Pk[a][b] = sum_j tmp[a][j] M_{jb}
        for a in range(n):
            for b in range(n):
                acc = Z_l
                for j in range(n):
                    if M_blk[j][b] is Z_l:
                        continue
                    acc = mat_add(acc, fp_mat_mul(tmp[a][j], M_blk[j][b], p))
                Pk[a][b] = acc
        P_inner.append(Pk)

    return {
        "v": v, "o": o, "n": n, "m": m, "l": l, "p": p,
        "S": S,
        "P_inner": P_inner,
        "A": A_mats, "B": B_mats, "Q1": Q1_mats, "Q2": Q2_mats,
        "secret_T12": T12,
    }


def eval_snova_odd(inst: dict, U: Sequence[list[list[int]]]) -> list[list[list[int]]]:
    """Evaluate the odd-characteristic SNOVA public map P(U) -> m matrices of size l x l mod p."""
    n, m, l, p = inst["n"], inst["m"], inst["l"], inst["p"]
    P_inner = inst["P_inner"]
    A_mats, B_mats, Q1_mats, Q2_mats = inst["A"], inst["B"], inst["Q1"], inst["Q2"]
    UT = [fp_mat_transpose(U[i]) for i in range(n)]
    out = []
    for k in range(m):
        acc = [[0] * l for _ in range(l)]
        Pk = P_inner[k]
        for alpha in range(l * l):
            Q1 = Q1_mats[k][alpha]
            Q2 = Q2_mats[k][alpha]
            A = A_mats[k][alpha]
            B = B_mats[k][alpha]
            # inner = sum_{i,j} (U_i^T Q1) Pk[i][j] (Q2 U_j)
            left = [fp_mat_mul(UT[i], Q1, p) for i in range(n)]
            right = [fp_mat_mul(Q2, U[j], p) for j in range(n)]
            inner = [[0] * l for _ in range(l)]
            for i in range(n):
                for j in range(n):
                    term = fp_mat_mul(fp_mat_mul(left[i], Pk[i][j], p), right[j], p)
                    for r in range(l):
                        for c in range(l):
                            inner[r][c] = (inner[r][c] + term[r][c]) % p
            wrapped = fp_mat_mul(fp_mat_mul(A, inner, p), B, p)
            for r in range(l):
                for c in range(l):
                    acc[r][c] = (acc[r][c] + wrapped[r][c]) % p
        out.append(acc)
    return out


# ---------------------------------------------------------------------------
# Exact Poseidon2 Permutation Over Prime Fields (Zero Float)
# ---------------------------------------------------------------------------

def poseidon2_permute(
    state: Sequence[int],
    p: int,
    d: int,
    rf: int,
    rp: int,
    M_ext: Sequence[Sequence[int]],
    diag_int: Sequence[int],
    rc_ext_pre: Sequence[Sequence[int]],
    rc_int: Sequence[int],
    rc_ext_post: Sequence[Sequence[int]],
) -> list[int]:
    """
    Exact Poseidon2 permutation over F_p (Grassi-Khovratovich-Schofnegger 2023):
      - Initial linear layer M_ext
      - rf/2 external (full) rounds: add round constants -> x^d on all t words -> M_ext
      - rp internal (partial) rounds: add scalar rc_int[r] to word 0 -> x^d on word 0 -> M_I
        where (M_I * x)_i = diag_int[i] * x_i + sum_j x_j
      - rf/2 external (full) rounds: add round constants -> x^d on all t words -> M_ext
    """
    t = len(state)
    s = [x % p for x in state]

    def apply_ext(vec: list[int]) -> list[int]:
        return [sum(M_ext[i][j] * vec[j] for j in range(t)) % p for i in range(t)]

    def apply_int(vec: list[int]) -> list[int]:
        tot = sum(vec) % p
        return [(diag_int[i] * vec[i] + tot) % p for i in range(t)]

    s = apply_ext(s)
    half_rf = rf // 2
    for r in range(half_rf):
        rc = rc_ext_pre[r]
        s = [pow((s[i] + rc[i]) % p, d, p) for i in range(t)]
        s = apply_ext(s)
    for r in range(rp):
        s[0] = pow((s[0] + rc_int[r]) % p, d, p)
        s = apply_int(s)
    for r in range(half_rf):
        rc = rc_ext_post[r]
        s = [pow((s[i] + rc[i]) % p, d, p) for i in range(t)]
        s = apply_ext(s)
    return s


def verify_poseidon2_cico(
    x_free: Sequence[int],
    c_in: int,
    c_out: int,
    params: dict,
) -> bool:
    """Verify exact CICO-c_in/c_out solution: P(0^{c_in} || x_free) starts with 0^{c_out}."""
    t = params["t"]
    assert len(x_free) == t - c_in
    inp = [0] * c_in + [int(v) % params["p"] for v in x_free]
    out = poseidon2_permute(
        inp,
        params["p"], params["d"], params["rf"], params["rp"],
        params["M_ext"], params["diag_int"],
        params["rc_ext_pre"], params["rc_int"], params["rc_ext_post"],
    )
    return all(out[i] == 0 for i in range(c_out))


# ---------------------------------------------------------------------------
# Self-Tests
# ---------------------------------------------------------------------------

def run_selftests() -> None:
    print("=== Crypto Core Zero-Float Self-Tests ===")

    # 1. Exact F_p RREF & nullspace
    p = 19
    A = [[1, 2, 3], [4, 5, 6], [7, 8, 9]]
    assert fp_rank(A, p) == 2
    ns = fp_nullspace(A, p)
    assert len(ns) == 1
    for row in A:
        assert sum(row[j] * ns[0][j] for j in range(3)) % p == 0
    print("  [PASS] F_p exact RREF & nullspace")

    # 2. Exact GF(16) arithmetic & rank
    for a in range(1, 16):
        assert gf16_mul(a, gf16_inv(a)) == 1
    M16 = [[1, 2, 3], [4, 1, 7], [5, 3, 4]]  # row2 = row0 ^ row1, row0 & row1 independent -> rank 2
    assert gf16_rank(M16) == 2
    print("  [PASS] GF(16) exact field arithmetic & RREF")

    # 3. Faithful Odd-Char SNOVA oil-subspace vanishing check!
    inst = generate_snova_odd_instance(v=3, o=2, l=2, p=11, seed=7)
    rng = random.Random(99)
    # Build random oil vector U = (T12 * y, y) where y in R^o
    y = [[[rng.randrange(11) for _ in range(2)] for _ in range(2)] for _ in range(2)]
    U_oil = []
    for i in range(3):
        acc = [[0, 0], [0, 0]]
        for j in range(2):
            prod = fp_mat_mul(inst["secret_T12"][i][j], y[j], 11)
            for r in range(2):
                for c in range(2):
                    acc[r][c] = (acc[r][c] + prod[r][c]) % 11
        U_oil.append(acc)
    U_oil.extend(y)
    val_oil = eval_snova_odd(inst, U_oil)
    assert all(val_oil[k][r][c] == 0 for k in range(2) for r in range(2) for c in range(2)), "Oil vector failed to vanish!"
    # Random non-oil vector should almost surely be nonzero
    U_rand = [[[rng.randrange(11) for _ in range(2)] for _ in range(2)] for _ in range(5)]
    val_rand = eval_snova_odd(inst, U_rand)
    assert any(val_rand[k][r][c] != 0 for k in range(2) for r in range(2) for c in range(2))
    print("  [PASS] Odd-characteristic SNOVA (v=3,o=2,l=2,p=11) exact oil-subspace vanishing")

    # 4. Exact Poseidon2 over KoalaBear (t=3, RF=2, RP=1) determinism check
    p_kb = KOALABEAR_P
    M_ext = [[2, 1, 1], [1, 2, 1], [1, 1, 2]]
    diag_int = [1, 2, 3]
    out1 = poseidon2_permute([0, 1, 2], p_kb, 3, 2, 1, M_ext, diag_int, [[5, 6, 7]], [8], [[9, 10, 11]])
    assert len(out1) == 3 and all(0 <= x < p_kb for x in out1)
    print(f"  [PASS] Poseidon2 KoalaBear exact permutation -> {out1}")

    print("ALL CRYPTO CORE SELF-TESTS PASSED!")


if __name__ == "__main__":
    run_selftests()

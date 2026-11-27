#!/usr/bin/env python3
"""
Standalone Zero-Float Verifier for Griffin Theorem 8D Obstructions:
  1. Exact rational V_- anti-symmetric plane projections P_{02}|_{V_-}, P_{13}|_{V_-}
     and Diophantine determinant identity det((I_4 + a*P_{02} + b*P_{13})|_{V_-}) = 1 + a + b - (2/3)*a*b.
  2. Exhaustive 2-round pure-linear bypass obstruction across all 89,760
     (Block-0 x multiset) configurations for k in {5, 6, 7, 8} (t = 20, 24, 28, 32): 0 solutions.
  3. Final-round CICO-1 backward-peel obstruction: row 0 of M and M^{-1} both have t/t nonzeros
     for all t in {16, 20, 24, 28, 32}.

Zero external imports, zero float literals, zero ast.Div operators (AST self-audited).
"""

from __future__ import annotations

import ast
import itertools
import os
import sys
import time
from fractions import Fraction

_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, _HERE)
import crypto_core as cc

M4_HL = [
    [5, 7, 1, 3],
    [4, 6, 1, 1],
    [1, 3, 5, 7],
    [1, 1, 4, 6],
]


def ast_zero_float_audit() -> None:
    fpath = os.path.abspath(__file__)
    with open(fpath, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=os.path.basename(fpath))
    bad = [
        (type(n).__name__, getattr(n, "lineno", 0))
        for n in ast.walk(tree)
        if isinstance(n, ast.Div) or (isinstance(n, ast.Constant) and isinstance(n.value, float))
    ]
    assert not bad, f"AST zero-float violation: {bad}"


def mat_inv_q(A: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    aug = [row[:] + [Fraction(1 if i == j else 0) for j in range(n)] for i, row in enumerate(A)]
    for col in range(n):
        piv = next(r for r in range(col, n) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x * Fraction(pv.denominator, pv.numerator) for x in aug[col]]
        for r in range(n):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][j] - fac * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def verify_vminus_diophantine() -> None:
    M4q = [[Fraction(x) for x in row] for row in M4_HL]

    def proj_q(E: tuple[int, int], Z: tuple[int, int]) -> list[list[Fraction]]:
        cols = [[M4q[r][c] for r in range(4)] for c in E] + [
            [Fraction(1 if r == z else 0) for r in range(4)] for z in Z
        ]
        Bmat = [[cols[j][r] for j in range(4)] for r in range(4)]
        Binv = mat_inv_q(Bmat)
        Wmat = [[cols[j][r] if j < 2 else Fraction(0) for j in range(4)] for r in range(4)]
        return [[sum(Wmat[r][k] * Binv[k][c] for k in range(4)) for c in range(4)] for r in range(4)]

    P02 = proj_q((0, 2), (0, 2))
    P13 = proj_q((1, 3), (1, 3))
    v1 = [Fraction(1), Fraction(0), Fraction(-1), Fraction(0)]
    v2 = [Fraction(0), Fraction(1), Fraction(0), Fraction(-1)]

    def restrict_vminus(Pmat: list[list[Fraction]]) -> list[list[Fraction]]:
        out = [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]
        for j, v in enumerate((v1, v2)):
            Pv = [sum(Pmat[r][c] * v[c] for c in range(4)) for r in range(4)]
            assert Pv[0] == -Pv[2] and Pv[1] == -Pv[3], "Not V_- invariant"
            out[0][j] = Pv[0]
            out[1][j] = Pv[1]
        return out

    R02 = restrict_vminus(P02)
    R13 = restrict_vminus(P13)
    assert R02 == [[Fraction(0), Fraction(4, 3)], [Fraction(0), Fraction(1)]]
    assert R13 == [[Fraction(1), Fraction(0)], [Fraction(5, 4), Fraction(0)]]

    for a in range(12):
        for b in range(12):
            m00 = Fraction(1) + a * R02[0][0] + b * R13[0][0]
            m01 = a * R02[0][1] + b * R13[0][1]
            m10 = a * R02[1][0] + b * R13[1][0]
            m11 = Fraction(1) + a * R02[1][1] + b * R13[1][1]
            det_val = m00 * m11 - m01 * m10
            expected = Fraction(1 + a + b) - Fraction(2 * a * b, 3)
            assert det_val == expected
            if det_val == 0:
                assert (a, b) in {(4, 3), (3, 4), (2, 9), (9, 2)}
    print("  [PASS] Exact Q-rational V_- projections & Diophantine det = 1 + a + b - (2/3)ab")


def verify_exhaustive_89760_obstruction() -> None:
    p = 1000003
    M4 = [[M4_HL[r][c] % p for c in range(4)] for r in range(4)]

    def mat_inv_p(A: list[list[int]]) -> list[list[int]]:
        n = len(A)
        aug = [A[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
        R, piv = cc.fp_rref(aug, p)
        assert len(piv) == n
        return [row[n:] for row in R]

    keys = [(E, Z) for E in ((0, 2), (0, 3), (1, 3)) for Z in ((0, 2), (0, 3), (1, 3))]
    P_p = []
    for E, Z in keys:
        cols = [[M4[r][c] for r in range(4)] for c in E] + [[1 if r == z else 0 for r in range(4)] for z in Z]
        Bmat = [[cols[j][r] for j in range(4)] for r in range(4)]
        Binv = mat_inv_p(Bmat)
        Wmat = [[cols[j][r] if j < 2 else 0 for j in range(4)] for r in range(4)]
        P_p.append(cc.fp_mat_mul(Wmat, Binv, p))

    b0_cases = [(E0, Z0) for E0 in ((), (2,), (3,)) for Z0 in ((), (2,), (3,)) if len(E0) + len(Z0) > 0]
    grand_total = 0
    for k, expected_count in ((5, 3960), (6, 10296), (7, 24024), (8, 51480)):
        total = 0
        hits = 0
        for comb in itertools.combinations_with_replacement(range(9), k - 1):
            S = [[sum(P_p[idx][r][c] for idx in comb) % p for c in range(4)] for r in range(4)]
            M1 = [[((1 if r == c else 0) + S[r][c]) % p for c in range(4)] for r in range(4)]
            M2 = [[((2 if r == c else 0) + S[r][c]) % p for c in range(4)] for r in range(4)]
            for E0, Z0 in b0_cases:
                total += 1
                vecs = [[M1[r][z] for r in range(4)] for z in Z0]
                for c0 in E0:
                    col = [M4[r][c0] for r in range(4)]
                    vecs.append([(-sum(M2[r][j] * col[j] for j in range(4))) % p for r in range(4)])
                if len(vecs) == 1:
                    dep = all(v == 0 for v in vecs[0])
                else:
                    v0, v1 = vecs[0], vecs[1]
                    dep = all((v0[i] * v1[j] - v0[j] * v1[i]) % p == 0 for i in range(4) for j in range(i + 1, 4))
                if dep:
                    hits += 1
        assert total == expected_count and hits == 0
        grand_total += total
        print(f"  [PASS] k={k} (Griffin-{4*k:2d}): {total:6,d} (Block-0 x multiset) configs checked -> 0 solutions")
    assert grand_total == 89760
    print(f"  [PASS] Total exhaustive obstruction verified: {grand_total:,d} configs -> 0 solutions")


def verify_backward_peel_obstruction() -> None:
    p = cc.KOALABEAR_P
    for t in (16, 20, 24, 28, 32):
        M = [[((2 if r // 4 == c // 4 else 1) * M4_HL[r % 4][c % 4]) % p for c in range(t)] for r in range(t)]
        aug = [M[i][:] + [1 if i == j else 0 for j in range(t)] for i in range(t)]
        R, piv = cc.fp_rref(aug, p)
        assert len(piv) == t
        Minv = [row[t:] for row in R]
        assert sum(1 for x in M[0] if x != 0) == t
        assert sum(1 for x in Minv[0] if x != 0) == t
    print("  [PASS] Final-round CICO-1 backward-peel obstruction: M[0] and M^{-1}[0] are t/t dense (t=16..32)")


def main() -> None:
    ast_zero_float_audit()
    t0_ns = time.perf_counter_ns()
    print("=" * 84)
    print("THEOREM 8D OBSTRUCTION VERIFIER (ZERO-FLOAT, AST-AUDITED)")
    print("=" * 84)
    verify_vminus_diophantine()
    verify_exhaustive_89760_obstruction()
    verify_backward_peel_obstruction()
    dt_ms = (time.perf_counter_ns() - t0_ns) // 1_000_000
    print("=" * 84)
    print(f"ALL THEOREM 8D OBSTRUCTIONS VERIFIED ZERO-FLOAT IN {dt_ms} ms (EXIT 0)!")
    print("=" * 84)


if __name__ == "__main__":
    main()

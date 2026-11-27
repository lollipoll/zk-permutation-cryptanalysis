# Crypto Campaign — Path A Publication & Formalization Plan

**Author:** Seth Rehwaldt  
**Trigger:** Immediately upon completion of Path B (Round 10 — Wide-Width `Griffin-24/28/32` 4-Round Bypass / Saturation Theorem).

---

## Two-Paper Split (Cleaner, Sharper, Stronger Venues)

### Paper 1: Griffin (`papers/griffin_subspace_cico/`)
- **Working Title:** *Three-Round Inversion Bypass, Division-Free Lucas Resultants, and Practical 8/10-Round KoalaBear & 6/9-Round Goldilocks CICO-1 Attacks on Griffin*
- **Core Theoretical Contributions:**
  1. **Theorem 6 (Alternating-Zero Horst Bypass & Even-Subspace Rank-2 Collapse):** Linearizes Round 0 and collapses Round 1 to degree $\le 3$ independent of $d$ on `Griffin-4k` ($k \ge 3$).
  2. **Theorem 7 (Anti-Symmetric Block-Pair 3-Round $x^{1/d}$ Inversion Bypass):** Bypasses all three $x^{1/d}$ inversions in Rounds 0, 1, 2 on `Griffin-4k` ($k \ge 4$), giving exact $R$-round CICO-1 degree $D_3 \cdot (d(2d+1))^{R-3}$.
  3. **Theorems 8A & 8B (Rank-1 Quadratic Collapse + Affine-Linear $[u^8]s_1^{(3)}$ Annihilation):** Forces both $s_0^{(2)}, s_1^{(2)}$ constant and $\deg(s_1^{(3)}) = 7$ on `Griffin-4k` ($k \ge 5$), yielding $D^{(8B)}(R, d) = (14d+8)\cdot d\cdot (d(2d+1))^{R-4}$ ($2.264\times$ collapse on $d = 7$, crossing $2^{23}$ for 6-round Goldilocks!).
  4. **Round 10 Theorem 8C / 8D:** Wide-width `Griffin-24/28/32` 4-round bypass or exact saturation + universal $k \ge 5$ 2-round linear obstruction + backward-peel analysis.
  5. **Algorithmic & Arithmetic Engines:** Universal division-free odd-$d$ Lucas resultant (eliminating tower inversions), cyclic wrap-around Euclidean Half-GCD (halving top-level NTT memory), exact 127-coset complete-field forward-NTT root-finder, and 16-point Radix-2 NTT over `Au7` ($\omega_{16} = 2^{12}$).
- **Experimental Trophy Case (`16+` Zero-Float Verified Witnesses):**
  - **`8/10`-round KoalaBear `Griffin-20`** (`deg = 29,172,150`, `29.5 min`, `< 260 MB` RAM)
  - **`6/9`-round (`2/3` full-round!) 64-bit Goldilocks `Griffin-20`** (`deg = 8,180,550`, `10.4 min`, `< 750 MB` RAM — shatters $2^{64}$ brute force!)
  - `5/9`-round 64-bit Goldilocks `Griffin-16/20/24` + `7/10`-round KoalaBear `Griffin-16/20` + `3..6`-round witnesses.
- **Exact Literature Positioning:** Compare directly against FreeLunch (`ePrint 2024/347`, CRYPTO 2024), CheapLunch (`ePrint 2025/2040`), Boeuf (2025), and Bak–Bariant–Hostettler–Neiger (`ePrint 2026/1281`, *Resultants Meet Resultant*, noting strict **CICO-1** vs. CICO-2 / SFTM).

---

### Paper 2: Poseidon2 (`papers/poseidon2_resultant_collapse/`)
- **Working Title:** *Anti-Symmetric Block-Pair Subspace Trails and Pole-at-Infinity Resultant Deflation for Unmodified Poseidon2 Over Small Prime Fields*
- **Core Theoretical Contributions:**
  1. **Theorem 4 (Complete-Intersection Linear-in-$d^{R_P}$ Resultant Collapse):** On unmodified official `Poseidon2` ($t = 24$, arbitrary invertible $M_4$ including Horizen Labs $M_4^{\text{HL}}$ and Plonky3 `circ(2,3,1,1)`), collapses bivariate CICO-2 resultant degree from quadratic $O(d^{2(R_F+R_P)})$ down to linear $d^{R_P+R_F-2}$ (`5,764,801x` collapse on BabyBear `d=7`, `1,953,125x` on Mersenne-31 `d=5`, `531,441x` on KoalaBear `d=3`).
  2. **Theorems 5, 5B, 5C (Pole-at-Infinity Resultant Valuation & Twisted-Cubic Deflation):** Exact slope-$s$ Sylvester valuation $v_Q(\operatorname{Res}_v(f,g)) = s(B-B')^2$ with explicit signed residue, extending linear-in-$d^{R_P}$ scaling to width $t = 16$ AND to **true 128-bit sponge capacity `c_in = 8`** on $t = 24$ for both `RF = 4` ($K = 3^{R_P+2}(3^{R_P-2}-1)$, up to `K = 42,987,672`) and `RF = 6` ($K = 3^{2r+6}$).
  3. **$\mathbb{F}_{p^2}$ Circle-Group Complex Radix-2 NTT for Mersenne-31 ($p = 2^{31}-1$):** Exploiting $|C| = p + 1 = 2^{31}$ for zero-overhead exact bivariate resultant interpolation on non-NTT-friendly M31.
  4. **Honest Security Assessment:** Beats 62-bit brute force up to `RF=4, RP=17` (`t=24`) / `RP=16` (`t=16`) / `RF=6, RP=12`, while full-round `RF=8, RP=14..22` remains honestly above brute force.
- **Experimental Trophy Case (`34` Zero-Float Verified Witnesses):**
  - `Poseidon2-31k` `t=24, TRUE c_in=8, RF=4, RP=8` (`62-bit CICO-8/2`, `K = 42,987,672`, `deg = 177,147`, `953s`, `34.6 MB` RAM)
  - `Poseidon2-31k` `t=24, TRUE c_in=8, RF=6, RP=1..2` (`deg = 39,366; 354,294`, `11s; 72s`)
  - `Poseidon2-31m` (M31, $d=5$) `RF=4, RP=3..5`, `Poseidon2-31b` (BabyBear, $d=7$) `RF=4, RP=3..4`, `t=16` `RF=4, RP=3..7`, `RF=6, RP=1..3`, `RF=8, RP=4` CICO-4/1.
- **Exact Literature Positioning:** Compare directly against `ePrint 2026/150` (Bak et al., EF bounties), `ePrint 2026/1281` (*Resultants Meet Resultant*), `ePrint 2026/1579` (*Slipway* — contrasting our **unmodified** official Plonky3/HL matrices against *Slipway*'s crafted RC-dependent MDS matrices), and `ePrint 2026/1792`.

---

## Shared Zero-Dependency Lean 4.36.0 Algebraic Kernel (Optional Gold-Standard Polish)
Formalize the 5 core pure-algebra theorems supporting BOTH papers with zero Mathlib / zero `sorry` / zero `native_decide`:
1. `CyclicHalfGCD.lean` — Euclidean matrix degree bound $\max \deg m_{ij} = \deg a - \deg r_k < N$ & cyclic wrap-around recovery mod $x^N - 1$.
2. `MultiCosetNTT.lean` — Complete-field coset partition $\mathbb{F}_p = \{0\} \sqcup \bigsqcup_{c=0}^{q-1} g^c H$ & multi-block forward-DFT folding.
3. `MonicLucasResultant.lean` — Universal odd-$d$ quadratic-binomial resultant identity over any commutative ring $R$.
4. `BlockKronecker.lean` — Exact inverse $((I_k + J_k)\otimes M_4)^{-1}$ and anti-symmetric block-pair nullspace invariance.
5. `PoleDeflation.lean` — Sylvester pole-at-infinity valuation formula $v_Q(\operatorname{Res}_v(f,g)) = s(B - B')^2$.

## Shared Reproducibility & Freeze Checklist
- Freeze `verify_all_witnesses.py` (0 external imports, 0 floats, AST zero-float self-audit, verifying all `50+` witnesses in `< 0.1s`).
- Archive all Rust solver sources (`koalabear_cico2_r8.rs`, `m31_cico2_res.rs`, `griffin_r8_record.rs`, `griffin_r9_goldilocks6.rs`, plus any R10 engine) with deterministic build & run commands + SHA-256 checksums.
- Compile both `main.tex` -> `main.pdf` with zero LaTeX/BibTeX warnings and write `CRYPTO_PAPERS_LOCKED.md`.

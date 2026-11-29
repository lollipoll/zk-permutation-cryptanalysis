# Algebraic Cryptanalysis of Unmodified Griffin and Poseidon2

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24642740.svg)](https://doi.org/10.5281/zenodo.24642740)

**Author:** Seth Rehwaldt  
**Repository:** <https://github.com/lollipoll/zk-permutation-cryptanalysis>  
**Zenodo DOI (all versions):** <https://doi.org/10.5281/zenodo.24642740> (`v1.0.0`: <https://doi.org/10.5281/zenodo.24642741>)  
**Contents:** Two research manuscripts (AMS LaTeX + compiled PDFs), a shared zero-dependency Lean 4.36.0 algebraic kernel (`CryptoAlgebra`), an AST-audited zero-float witness & obstruction verification suite (`51/51` explicit CICO witnesses verified in `31 ms`), and six zero-dependency, zero-warning Rust solver engines.

---

## Papers

### 1. Griffin — Strict CICO-1 Subspace Trails, Degree-Collapse Hierarchy, & Saturation
- **Title:** *Three-Round Inversion Bypass, Division-Free Lucas Resultants, and Practical 8/10-Round KoalaBear & 6/9-Round Goldilocks CICO-1 Attacks on Griffin*
- **Manuscript:** [`griffin_subspace_cico/main.pdf`](griffin_subspace_cico/main.pdf) (14 pages) | [`main.tex`](griffin_subspace_cico/main.tex) | [`refs.bib`](griffin_subspace_cico/refs.bib)
- **Key Results:**
  - **Theorems 6, 7, 8A, 8B, 8C:** Three-round $x^{1/d}$ inversion bypass ($t = 4k \ge 16$), rank-1 $4{:}5$ quadratic collapse and affine-linear $[u^8]s_1^{(3)}$ annihilation ($t \ge 20$, $D^{(8B)}(R, d) = (14d+8)d(d(2d+1))^{R-4}$), and extra-$\tau$ quadratic annihilation of $[u^7]s_1^{(3)}$ ($t \ge 24$, $D^{(8C)}(R, d) = (12d+8)d(d(2d+1))^{R-4}$, $2.609\times$ below the 3-round bypass for $d = 7$).
  - **Theorem 8D (Exact Saturation & Obstructions):** Exact quadratic-precomputation ceiling at $[u^6]s_1^{(3)}$; exact $V_-$ Diophantine equation $(2a-3)(2b-3)=15$ with $0$ Block-0-compatible 2-round linear solutions across all $89{,}760$ configurations for $k \in \{5,6,7,8\}$; and final-round CICO-1 backward-peel obstruction.
  - **17 Zero-Float Verified CICO-1 Witnesses:** Including **8/10-round KoalaBear Griffin-20** ($\deg = 29{,}172{,}150$, `1,770 s`, `< 260 MB` RAM), **6/9-round ($2/3$ full-round) 64-bit Goldilocks Griffin-20** ($\deg = 8{,}180{,}550$, `625 s`, `< 750 MB` RAM, shattering $2^{64}$ brute force), and **5/9-round 64-bit Goldilocks Griffin-24** ($\deg = 67{,}620$, `48.7 s`, `< 30 MB` RAM).

### 2. Poseidon2 — Anti-Symmetric Trails & Sylvester Pole-at-Infinity Deflation (Unmodified Official Parameters)
- **Title:** *Anti-Symmetric Block-Pair Subspace Trails and Pole-at-Infinity Resultant Deflation for Unmodified Poseidon2 Over Small Prime Fields*
- **Manuscript:** [`poseidon2_resultant_collapse/main.pdf`](poseidon2_resultant_collapse/main.pdf) (10 pages) | [`main.tex`](poseidon2_resultant_collapse/main.tex) | [`refs.bib`](poseidon2_resultant_collapse/refs.bib)
- **Key Results:**
  - **Theorem 4 (Complete-Intersection Linear-in-$d^{R_P}$ Collapse):** Collapses bivariate CICO-2 Sylvester resultant degree on **unmodified** official Horizen Labs ($M_4^{\mathrm{HL}}$) and Plonky3 ($M_4^{\mathrm{CIRC}}$) Poseidon2 ($t = 24$, Plonky3 internal diagonals, SHAKE256 RC) down to linear $d^{R_P + 2}$ (`531,441x` KoalaBear, `1,953,125x` Mersenne-31, `5,764,801x` BabyBear).
  - **Theorems 5, 5B, 5C (Sylvester Pole-at-Infinity Valuation & Deflation):** Hungarian-dual combinatorial proof of $v_Q(\operatorname{Res}_v(f,g)) \ge s(B - B')^2$ with exact signed residue, restoring linear-in-$3^{R_P}$ scaling on $t = 16$ and on **true 128-bit sponge capacity $c_{\mathrm{in}} = 8$** ($t = 24$, $R_F = 4$ up to $K = 42{,}987{,}672$, and $R_F = 6$ with $K = 3^{2r+6}$).
  - **$\mathbb{F}_{p^2}$ Circle-Group Complex Radix-2 NTT:** Exploits $|C| = p + 1 = 2^{31}$ over Mersenne-31 ($p = 2^{31}-1$).
  - **34 Zero-Float Verified Witnesses + Honest Security Assessment:** Highlighted by `Poseidon2-31k` ($t = 24$, **true $c_{\mathrm{in}} = 8$**, $R_F = 4, R_P = 8$, 62-bit CICO-8/2, $\deg = 177{,}147$ in `953 s` / `34.6 MB` RAM) and $R_F = 6, R_P = 2$ ($\deg = 354{,}294$ in `72.3 s`). Beats 62-bit brute force up to $R_F = 4, R_P = 17$ ($t = 24$) / $R_P = 16$ ($t = 16$) / $R_F = 6, R_P = 12$; full-round $R_F = 8, R_P = 14\text{--}22$ honestly remains above brute force.

---

## Shared Zero-Dependency Lean 4.36.0 Algebraic Kernel (`lean/`)

Five core pure-algebraic foundations supporting both papers are formally verified in [`lean/CryptoAlgebra/`](lean/CryptoAlgebra/) (`1,598` lines, **0 Mathlib, 0 `sorry`, 0 `native_decide`, 0 custom axioms**):

| Module | Proved Theorems | Axioms |
| :--- | :--- | :--- |
| `BlockKronecker.lean` | `blockKron_left_inv`, `blockKron_right_inv`, `blockKron_zero_sum_diag`, `M4_HL_adj_mul` | `[propext, Classical.choice, Quot.sound]` |
| `MonicLucasResultant.lean` | `lucasResultant_mul_A2_pow_eq_zero`, `lucasResultant_eq_zero_of_cancel` | `[propext]` |
| `CyclicHalfGCD.lean` | `euclidRowMaxDeg_exact`, `cyclic_wraparound_recovery` | `[propext, Classical.choice, Quot.sound]` |
| `MultiCosetNTT.lean` | `expToCoset_cosetToExp`, `multi_coset_dft_folding`, `goldilocks_omega16_order` | `[propext, Choice, Quot]` / *none* |
| `PoleDeflation.lean` | `sylvester_pole_valuation_bound`, `poseidon2_thm5C_deflated_deg`, `griffinDeg_closed_form`, `griffin_Vminus_nat_solutions` | `[propext, Classical.choice, Quot.sound]` |

*(Scope note: The multi-round symbolic instantiations of Griffin and Poseidon2 are proved analytically in the manuscripts and independently verified via exact zero-float Python against all 51 explicit witnesses and the 89,760-configuration obstruction audit.)*

---

## Quick Verification

1. **Verify all 51 explicit CICO witnesses (`34` Poseidon2 + `17` Griffin, AST zero-float audited, `~31 ms`):**
   ```bash
   python3 -I -B code/verify_all_witnesses.py
   ```
2. **Verify Theorem 8D obstructions (`Q`-rational $V_-$, all `89,760` Block-0 configs, backward-peel, `~356 ms`):**
   ```bash
   python3 -I -B code/verify_theorem8d_obstruction.py
   ```
3. **Build and axiom-audit the zero-dependency Lean 4.36.0 kernel (requires Lean `v4.36.0`):**
   ```bash
   cd lean && lake build
   ```
4. **Compile all 6 zero-dependency Rust solver engines with `-D warnings`:**
   ```bash
   bash code/build_rust.sh
   ```

## License

MIT License — see [`LICENSE`](LICENSE).

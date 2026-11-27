# Anti-Symmetric Block-Pair Subspace Trails and Pole-at-Infinity Resultant Deflation for Unmodified Poseidon2 Over Small Prime Fields

**Author:** Seth Rehwaldt  
**Manuscript:** `main.tex`, `refs.bib`, `main.pdf` (10 pages, AMS `amsart`, 0 LaTeX/BibTeX warnings, 0 overfull boxes)

## Highlights
- **Theorem 4 (Complete-Intersection Linear-in-$d^{R_P}$ Collapse):** Collapses bivariate CICO-2 Sylvester resultant degree on unmodified official `Poseidon2` ($t=24$, `M4_HL` and `M4_CIRC`, Plonky3 diagonal, SHAKE256 RC) from quadratic Bézout down to linear $d^{R_P+2}$ (`531,441x` KoalaBear, `1,953,125x` M31, `5,764,801x` BabyBear).
- **Theorems 5, 5B, 5C (Sylvester Pole-at-Infinity Valuation & Twisted-Cubic Deflation):** Combinatorial Hungarian-dual proof that $v_Q(\operatorname{Res}_v(f,g)) \ge s(B-B')^2$ with exact signed residue $(-1)^{(B-B')B'}\operatorname{Res}(\bar{f},\bar{g})\operatorname{Res}(F_{\mathrm{top}},G_{\mathrm{top}})$, restoring linear-in-$3^{R_P}$ scaling on $t=16$ AND on **true 128-bit sponge capacity `c_in = 8`** ($t=24$, `RF=4` up to $K = 42{,}987{,}672$, and `RF=6` with $K = 3^{2r+6}$).
- **$\mathbb{F}_{p^2}$ Circle-Group Complex Radix-2 NTT:** Exploits $|C| = p+1 = 2^{31}$ over Mersenne-31 ($p = 2^{31}-1$) with exact `im == 0` integrity checking across all $131{,}072$ coefficients.
- **34 Zero-Float Verified Explicit Witnesses + Honest Security Assessment:** Highlighted by `Poseidon2-31k t=24, TRUE c_in=8, RF=4, RP=8` (`62-bit CICO-8/2`, `deg = 177,147`, `953 s`, `34.6 MB` RAM) and `RF=6, RP=2` (`deg = 354,294`, `72.3 s`). Beats 62-bit BF up to `RF=4, RP=17` (`t=24`) / `RP=16` (`t=16`) / `RF=6, RP=12`; full-round `RF=8, RP=14..22` honestly stays above BF.
- **Zero-Dependency Lean 4.36.0 Formalization:** `../lean/` (`CryptoAlgebra`, including the complete Hungarian-dual proof of `sylvester_pole_valuation_bound`).

## Quick Reproduction (Single-Line Commands)
- Verify all 51 explicit witnesses (AST-audited zero-float, ~33 ms):  
  `python3 -I -B ../code/verify_all_witnesses.py`
- Build & axiom-audit shared Lean 4.36.0 kernel (16/16 jobs):  
  `cd ../lean && /home/seth/Math/.toolchains/lean-4.36.0-linux/bin/lake build`
- Recompile PDF:  
  `pdflatex -interaction=nonstopmode main.tex && bibtex main && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex`

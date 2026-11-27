# Three-Round Inversion Bypass, Division-Free Lucas Resultants, and Practical 8/10-Round KoalaBear & 6/9-Round Goldilocks CICO-1 Attacks on Griffin

**Author:** Seth Rehwaldt  
**Manuscript:** `main.tex`, `refs.bib`, `main.pdf` (14 pages, AMS `amsart`, 0 LaTeX/BibTeX warnings, 0 overfull boxes)

## Highlights
- **Theorems 6, 7, 8A, 8B, 8C:** Complete univariate CICO-1 degree-collapse hierarchy on unmodified Griffin ($M = (I_k + J_k) \otimes M_4^{\mathrm{HL}}$, SHAKE256 RC) across $t \in \{12, 16, 20, 24\}$ and all odd $d \ge 3$, bypassing all three $x^{1/d}$ inversions in Rounds $0, 1, 2$ and achieving $D^{(8B)}(R, d) = (14d + 8)d(d(2d+1))^{R-4}$ ($t \ge 20$) and $D^{(8C)}(R, d) = (12d + 8)d(d(2d+1))^{R-4}$ ($t \ge 24$).
- **Theorem 8D:** Exact quadratic-precomputation saturation at $[u^6]s_1^{(3)}$, exact $V_-$ Diophantine equation $(2a-3)(2b-3)=15$ with $0$ Block-0-compatible solutions across all $89{,}760$ configurations for $k \in \{5,6,7,8\}$, and final-round CICO-1 backward-peel obstruction.
- **17 Zero-Float Verified Explicit CICO-1 Witnesses:** Including `8/10`-round KoalaBear `Griffin-20` ($\deg = 29{,}172{,}150$, `1770 s`, `< 260 MB` RAM), `6/9`-round (`2/3` full-round) 64-bit Goldilocks `Griffin-20` ($\deg = 8{,}180{,}550$, `625 s`, `< 750 MB` RAM, shattering $2^{64}$ brute force), and `5/9`-round 64-bit Goldilocks `Griffin-24` ($\deg = 67{,}620$, `48.7 s`, `< 30 MB` RAM).
- **Zero-Dependency Lean 4.36.0 Formalization:** `../lean/` (`CryptoAlgebra`, 1,598 lines, 0 Mathlib, 0 `sorry`, 0 `native_decide`).

## Quick Reproduction (Single-Line Commands)
- Verify all 51 explicit witnesses (AST-audited zero-float, ~33 ms):  
  `python3 -I -B ../code/verify_all_witnesses.py`
- Build & axiom-audit shared Lean 4.36.0 kernel (16/16 jobs):  
  `cd ../lean && /home/seth/Math/.toolchains/lean-4.36.0-linux/bin/lake build`
- Recompile PDF:  
  `pdflatex -interaction=nonstopmode main.tex && bibtex main && pdflatex -interaction=nonstopmode main.tex && pdflatex -interaction=nonstopmode main.tex`

# Crypto Campaign — Publication & Formalization Lock Record

**Author:** Seth Rehwaldt  
**Lock Date:** 2026-11-27  
**Status:** **LOCKED & VERIFIED** (2 publication-ready AMS PDFs + 1,598-line zero-dependency Lean 4.36.0 algebraic kernel + 51/51 AST-audited zero-float explicit witnesses + 6 archived Rust solver engines)

---

## 1. Frozen Deliverables

1. **Paper 1 — Griffin (`griffin_subspace_cico/`):**
   - `main.tex`, `refs.bib`, `main.pdf` (**14 pages**, `451,085` bytes, **0 errors, 0 warnings, 0 overfull boxes**), `README.md`.
   - Theorems 6, 7, 8A, 8B, 8C, 8D; division-free odd-$d$ Lucas resultant, cyclic Half-GCD, 127-coset complete-field forward-NTT root-finder, 16-point Goldilocks `Au7` NTT; **17 explicit zero-float verified CICO-1 witnesses** (`8/10` KoalaBear `Griffin-20` in `1770s`/`<260 MB`, `6/9` 64-bit Goldilocks `Griffin-20` in `625s`/`<750 MB`, `5/9` 64-bit Goldilocks `Griffin-24` in `48.7s`).
2. **Paper 2 — Poseidon2 (`poseidon2_resultant_collapse/`):**
   - `main.tex`, `refs.bib`, `main.pdf` (**10 pages**, `465,680` bytes, **0 errors, 0 warnings, 0 overfull boxes**), `README.md`.
   - Theorems 4, 5, 5B, 5C; universal Hungarian-dual Sylvester pole-at-infinity valuation theorem; $\mathbb{F}_{p^2}$ circle-group complex Radix-2 NTT over Mersenne-31; **34 explicit zero-float verified witnesses** on unmodified official `M4_HL` + Plonky3 diagonal + SHAKE256 RC (`TRUE c_in=8, RF=4, RP=8` in `953s`/`34.6 MB`, `TRUE c_in=8, RF=6, RP=2` in `72.3s`, M31 `RP=5` `1,953,125x`, BabyBear `RP=4` `5,764,801x`); honest security assessment on full-round `RF=8, RP=14..22`.
3. **Shared Zero-Dependency Lean 4.36.0 Algebraic Kernel (`lean/`):**
   - **1,598 lines** across `CryptoAlgebra.lean` and 6 modules (`CommRing.lean`, `BlockKronecker.lean`, `MonicLucasResultant.lean`, `CyclicHalfGCD.lean`, `MultiCosetNTT.lean`, `PoleDeflation.lean`).
   - `lake build`: **16/16 jobs succeeded**, **0 errors, 0 warnings**, **0 Mathlib**, **0 `sorry`**, **0 `native_decide`**, **0 custom axioms**.
   - All 15 audited `#print axioms` theorems depend strictly on subsets of `[propext, Classical.choice, Quot.sound]` (`goldilocks_omega16_order` depends on **no axioms**).
4. **Archived Reproducibility Suite (`code/`):**
   - `verify_all_witnesses.py` + `crypto_core.py`: **51/51 explicit witnesses (`34` Poseidon2 + `17` Griffin) PASS in `33 ms`** under `python3 -I -B`, with built-in AST audit confirming **0 `float` literals and 0 `ast.Div` operators**.
   - Archived Rust solver engines: `koalabear_cico2_r8.rs`, `m31_cico2_res.rs`, `babybear_cico2_fast.rs`, `griffin_r6_record.rs`, `griffin_r8_record.rs`, `griffin_r9_goldilocks6.rs`.

---

## 2. Single-Line Verification Commands

- Verify all 51 explicit witnesses + zero-float AST audit:  
  `python3 -I -B /home/seth/Crypto/papers/code/verify_all_witnesses.py`
- Rebuild and axiom-audit Lean 4.36.0 kernel:  
  `cd /home/seth/Crypto/papers/lean && /home/seth/Math/.toolchains/lean-4.36.0-linux/bin/lake build`
- Verify frozen SHA-256 checksums:  
  `cd /home/seth/Crypto/papers && sha256sum -c <(grep -E '^[0-9a-f]{64}  ' CRYPTO_PAPERS_LOCKED.md)`

---

## 3. Frozen SHA-256 Checksums

```text
44cbe1dc77b89c53ea11724d1164a0786e569759d7dca4cdc731a4b690eb2cc8  README.md
32982221bde3675fc3f99e85d25b2461d9639f7c1f53ba49c4ac4271177892b1  LICENSE
bdc2b2ae6a2147ae6a9e0161d225b9a6cfdfd9e2d78c3c8278e4a4b0977edaba  .gitignore
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean/lean-toolchain
1707d5d830e7222f431a75819128b70695d069d163b3d16358d7bea7dced065f  lean/lakefile.toml
fb7737e3ff2225f8d80d7cc986db7e570ad6ec0d7118eaa659d26aa231a26e6a  lean/CryptoAlgebra.lean
1ae6d746e5c30745d20ef99d9451f027d9b375f063a4885a16c9d5e5ad5fad6a  lean/CryptoAlgebra/BlockKronecker.lean
43546fa056b484eab1e067b68e0fb78fb65a1246c9899cd5dfa181ea2e806461  lean/CryptoAlgebra/CommRing.lean
5ba5b35c1a9af8920041d99afc678a10cdb3e65995595910a24b4fc9b57bac9e  lean/CryptoAlgebra/CyclicHalfGCD.lean
b93a7078372aa49cb9b842de1d9265551e45e383d77f431debda8e91073b775c  lean/CryptoAlgebra/MonicLucasResultant.lean
de7874aa097d282c2205089fc14decd3be913cf42b389913569f3200ee74a49c  lean/CryptoAlgebra/MultiCosetNTT.lean
f399723e0b0bf5fb0bfdf5c04954694699a246687671271ffb68a5e2cd3d3ee3  lean/CryptoAlgebra/PoleDeflation.lean
2626d4d4a4f64455e2515bef4271c77dd92c34e606b134aa32b19f49a257dc5a  code/verify_all_witnesses.py
e63b38745d04de6afbc7c45e042a37f082473998181be561d6e5aa1b6ccadb7e  code/verify_theorem8d_obstruction.py
eb770beb3a802d6d400afa422e1c20c317265a389a5fef9ffed9babcf7b22d0d  code/crypto_core.py
b330a7c8ccec571e94b8633e1dbe7478cd853bbd89228b12bd1b75dd3943b668  code/build_rust.sh
017418e2751ee135f5a2e37755776b75509d23c56c738249a2c05e0b30b561c2  code/babybear_cico2_fast.rs
e5cc65b43eff4e2951c5e86515341ef4d55991abc802e7983db2ca70117749ef  code/griffin_r6_record.rs
2ef73ffa43560a8d8d1e5da1f99dff0e79e129a051d0b3cecaa338edb1dae701  code/griffin_r8_record.rs
7a8044bb812ab95f0fc505611480df3e59879d1e7ee86f50814e40c8a823da78  code/griffin_r9_goldilocks6.rs
7baea3c0a0f20b70042efe3dbb076fdab1de73621355d3cf7206c2a3b643b5ed  code/koalabear_cico2_r8.rs
527d80eebeb6b3b2848d4381b7d22cbf857228d9b462839f03e604c896848e3b  code/m31_cico2_res.rs
37fa2a8fd565e5e65a1156920953169f1c5a51178385ea51b02a8ee12a9f47ec  griffin_subspace_cico/main.tex
ae863b02c0e3ca66550641c33f132db83d59e08cd26abb419d1c749f170eec3c  griffin_subspace_cico/refs.bib
381eab90b49a97e3acc0ed33be0c6ea70dfcd86c711a80cc80b721be0765bcd9  griffin_subspace_cico/main.pdf
76eb41c82a0e172c5f2dc3fcaf70ca7c72b10a3356b780d58a359cb94ac423d2  poseidon2_resultant_collapse/main.tex
ae863b02c0e3ca66550641c33f132db83d59e08cd26abb419d1c749f170eec3c  poseidon2_resultant_collapse/refs.bib
98157484edac452f54e9038d0405e6980a37fbb6934f65d9d6ddc5b9819da328  poseidon2_resultant_collapse/main.pdf
```

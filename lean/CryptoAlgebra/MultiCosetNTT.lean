/-
  CryptoAlgebra/MultiCosetNTT.lean
  Formal Lean 4 proofs of the Multi-Coset Complete-Field NTT Root-Finding Theorem
  (used in our 8/10-round KoalaBear Griffin-20 Witness #49 engine `griffin_r8_record.rs`)
  and the 16-Point Goldilocks Radix-2 NTT Root Theorem (used in our 6/9-round
  64-bit Goldilocks Griffin-20 Witness #50 engine `griffin_r9_goldilocks6.rs`):
    1. Exact bijection Fin q × Fin N ≃ Fin (q * N) via (c, j) ↦ c + q * j,
       certifying the disjoint complete-field coset partition F_p = {0} ⊔ ⋃_{c < q} g^c H.
    2. Exact multi-block forward-DFT folding identity over ANY CommRing R with ω^N = 1:
       P(g^c ω^j) = ∑_{k=0}^{N-1} ( (∑_{l=0}^{r-1} g^{c l N} L_{l,k}) * g^{ck} ) * ω^{jk}.
    3. Exact Goldilocks 16th-root-of-unity certification: (2^12)^8 ≡ -1 and (2^12)^16 ≡ 1
       modulo P_GL = 2^64 - 2^32 + 1!
-/
import CryptoAlgebra.CommRing

namespace CryptoAlgebra

open CommRing

/-! ## Part 1: Exact Complete-Field Coset Index Bijection (`Fin q × Fin N ≃ Fin (q * N)`) -/

def cosetToExp {q N : Nat} (c : Fin q) (j : Fin N) : Fin (q * N) :=
  ⟨c.val + q * j.val, by
    have hc := c.isLt
    have hj := j.isLt
    have h1 : q * j.val + q ≤ q * N := by
      have : j.val + 1 ≤ N := hj
      have := Nat.mul_le_mul_left q this
      simpa [Nat.mul_add] using this
    omega⟩

def expToCoset {q N : Nat} (hq : 0 < q) (t : Fin (q * N)) : Fin q × Fin N :=
  (⟨t.val % q, Nat.mod_lt t.val hq⟩,
   ⟨t.val / q, Nat.div_lt_of_lt_mul t.isLt⟩)

theorem expToCoset_cosetToExp {q N : Nat} (hq : 0 < q) (c : Fin q) (j : Fin N) :
    expToCoset hq (cosetToExp c j) = (c, j) := by
  have hc := c.isLt
  apply Prod.ext
  · apply Fin.ext
    dsimp only [expToCoset, cosetToExp]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
  · apply Fin.ext
    dsimp only [expToCoset, cosetToExp]
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hc, Nat.zero_add]

theorem cosetToExp_expToCoset {q N : Nat} (hq : 0 < q) (t : Fin (q * N)) :
    let p := expToCoset hq t
    cosetToExp p.1 p.2 = t := by
  apply Fin.ext
  dsimp only [cosetToExp, expToCoset]
  rw [Nat.add_comm, Nat.div_add_mod]

/-! ## Part 2: Exact Multi-Block Forward-DFT Folding Over ANY `CommRing R` -/

section MultiBlockFolding

variable {R : Type u} [CommRing R]

/-- Evaluates a multi-block polynomial `P(u) = ∑_{l=0}^{r-1} u^{l*N} * (∑_{k=0}^{N-1} L l k * u^k)`. -/
def evalMultiBlock (r N : Nat) (L : Nat → Nat → R) (u : R) : R :=
  sumRange r (fun l => rpow u (l * N) * sumRange N (fun k => L l k * rpow u k))

/-- Folded degree-`< N` coset polynomial coefficient `Q_c[k] = (∑_{l=0}^{r-1} g^{c*l*N} * L l k) * g^{c*k}`. -/
def foldedCosetCoeff (r N : Nat) (L : Nat → Nat → R) (g : R) (c k : Nat) : R :=
  sumRange r (fun l => rpow g (c * l * N) * L l k) * rpow g (c * k)

/-- Forward DFT evaluation of `Q_c` at `ω^j`: `∑_{k=0}^{N-1} Q_c[k] * ω^{j*k}`. -/
def forwardDFTEval (N : Nat) (Q : Nat → R) (ω : R) (j : Nat) : R :=
  sumRange N (fun k => Q k * rpow ω (j * k))

/-- **Main Theorem (Exact Multi-Coset Forward-DFT Folding Identity):**
    Over ANY commutative ring `R`, if `ω^N = 1`, then for EVERY coset `c : Nat`
    and EVERY root index `j : Nat`:
      `evalMultiBlock r N L (g^c * ω^j) = forwardDFTEval N (foldedCosetCoeff r N L g c) ω j`. -/
theorem multi_coset_dft_folding (r N : Nat) (L : Nat → Nat → R) (g ω : R)
    (hω : rpow ω N = 1) (c j : Nat) :
    evalMultiBlock r N L (rpow g c * rpow ω j) =
    forwardDFTEval N (foldedCosetCoeff r N L g c) ω j := by
  dsimp only [evalMultiBlock, forwardDFTEval, foldedCosetCoeff]
  -- Simplify `(g^c * ω^j)^{l*N} = g^{c*l*N}` using `ω^N = 1`!
  have hblk : ∀ l : Nat, rpow (rpow g c * rpow ω j) (l * N) = rpow g (c * l * N) := by
    intro l
    rw [mul_rpow, ← rpow_mul, ← rpow_mul]
    have hω_pow : rpow ω (j * (l * N)) = 1 := by
      have hmul : j * (l * N) = N * (j * l) := by
        rw [Nat.mul_comm l N, Nat.mul_left_comm j N l]
      rw [hmul, rpow_mul, hω, one_rpow]
    rw [hω_pow, mul_one, Nat.mul_assoc]
  -- Push outer factor inside `sumRange N`, then swap `sumRange r` and `sumRange N`!
  have hlhs :
      sumRange r (fun l => rpow (rpow g c * rpow ω j) (l * N) *
        sumRange N (fun k => L l k * rpow (rpow g c * rpow ω j) k)) =
      sumRange r (fun l => sumRange N (fun k =>
        (rpow g (c * l * N) * L l k) * rpow g (c * k) * rpow ω (j * k))) := by
    apply sumRange_congr
    intro l _
    rw [hblk l, mul_sumRange]
    apply sumRange_congr
    intro k _
    rw [mul_rpow, ← rpow_mul, ← rpow_mul, ← mul_assoc, ← mul_assoc]
  rw [hlhs, sumRange_comm]
  apply sumRange_congr
  intro k _
  rw [sumRange_mul, sumRange_mul]

end MultiBlockFolding

/-! ## Part 3: Concrete 64-Bit Goldilocks Exact 16th Root of Unity (`ω_16 = 2^12`) -/

/-- The 64-bit Goldilocks prime `P_GL = 2^64 - 2^32 + 1`. -/
def P_GL : Nat := 18446744069414584321

theorem P_GL_eq : P_GL = 2 ^ 64 - 2 ^ 32 + 1 := by decide

/-- Exact primitive 16th root of unity `ω_16 = 2^12 = 4096` modulo `P_GL`
    (verified directly by kernel reduction: `(2^12)^8 ≡ P_GL - 1` and `(2^12)^16 ≡ 1`). -/
theorem goldilocks_omega16_half : (4096 ^ 8) % P_GL = P_GL - 1 := by decide
theorem goldilocks_omega16_order : (4096 ^ 16) % P_GL = 1 := by decide

/-- Exact KoalaBear prime `P_KB = 2^31 - 2^24 + 1 = 127 * 2^24 + 1` factorization
    (locking the 127-coset complete-field NTT partition!). -/
def P_KB : Nat := 2130706433

theorem P_KB_coset_factor : P_KB = 127 * (2 ^ 24) + 1 := by decide

end CryptoAlgebra

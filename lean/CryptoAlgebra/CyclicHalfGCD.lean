/-
  CryptoAlgebra/CyclicHalfGCD.lean
  Formal Lean 4 proofs of the Cyclic Wrap-Around Half-GCD theorems (Round 8–9):
    1. Sharp Euclidean step-matrix degree bound: for any Euclidean remainder degree
       sequence d_0 >= d_1 > d_2 > ... > d_k, the maximum entry degree of the k-th
       step matrix satisfies D_{k+1} = d_0 - d_k (strictly < N whenever d_0 < N!).
    2. Exact Cyclic Wrap-Around Recovery Theorem over ANY CommRing R (no roots of unity!):
       if deg(m00), deg(m01), deg(a), deg(b), deg(r) < N and m00*a + m01*b = r,
       then reducing the products modulo (x^N - 1) — i.e., length-N cyclic convolution —
       recovers the EXACT remainder r identically, even when deg(m_{ij}) + deg(a) >= N!
-/
import CryptoAlgebra.CommRing

namespace CryptoAlgebra

open CommRing

/-! ## Part 1: Sharp Euclidean Step-Matrix Degree Bound -/

/-- Recurrence for the maximum entry degree `D_i` of row `i` in the Euclidean step matrix:
    `v_0 = (1, 0)` (`D_0 = 0`), `v_1 = (0, 1)` (`D_1 = 0`),
    `v_{i+1} = v_{i-1} - q_i v_i` with `deg(q_i) = d_{i-1} - d_i`. -/
def euclidRowMaxDeg (d : Nat → Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | i + 2 => max (euclidRowMaxDeg d i) ((d i - d (i + 1)) + euclidRowMaxDeg d (i + 1))

/-- **Theorem (Sharp Euclidean Matrix Degree Invariant):**
    For any strictly descending remainder degree sequence `d_0 ≥ d_1` and `d_{i+1} < d_i`
    (for `i ≥ 1`), the `k`-th step matrix row degree satisfies `D_{k+1} = d_0 - d_k` for all `k ≥ 1`. -/
theorem euclidRowMaxDeg_exact (d : Nat → Nat)
    (h01 : d 1 ≤ d 0)
    (hdesc : ∀ i, 1 ≤ i → d (i + 1) < d i) :
    ∀ k, 1 ≤ k → euclidRowMaxDeg d (k + 1) = d 0 - d k := by
  -- Prove stronger invariant: `d k ≤ d 0` and `D_k ≤ d_0 - d_{k-1}` alongside `D_{k+1} = d_0 - d_k`
  have hle0 : ∀ k, d k ≤ d 0 := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
      cases k with
      | zero => exact h01
      | succ m =>
        have hlt := hdesc (m + 1) (by omega)
        omega
  have hpair : ∀ k, 1 ≤ k →
      euclidRowMaxDeg d k ≤ d 0 - d k ∧ euclidRowMaxDeg d (k + 1) = d 0 - d k := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        -- k = 1: D_1 = 0 ≤ d_0 - d_1, D_2 = max 0 ((d_0 - d_1) + 0) = d_0 - d_1
        simp only [euclidRowMaxDeg]
        omega
      | succ n =>
        have hprev := ih (by omega)
        have hlt := hdesc (n + 1) (by omega)
        have hle_n := hle0 (n + 1)
        have hle_sn := hle0 (n + 2)
        have hD_sn : euclidRowMaxDeg d (n + 2) = d 0 - d (n + 1) := hprev.2
        refine ⟨by omega, ?_⟩
        change max (euclidRowMaxDeg d (n + 1)) ((d (n + 1) - d (n + 2)) + euclidRowMaxDeg d (n + 2)) = d 0 - d (n + 2)
        rw [hD_sn]
        have hlt' : d (n + 2) < d (n + 1) := hlt
        have h1 : euclidRowMaxDeg d (n + 1) ≤ d 0 - d (n + 1) := hprev.1
        omega
  intro k hk
  exact (hpair k hk).2

/-- Immediate corollary: whenever `d 0 < N`, EVERY entry of the `k`-th Euclidean step matrix
    has degree strictly less than `N`! -/
theorem euclidRowMaxDeg_lt (d : Nat → Nat) (N : Nat)
    (h01 : d 1 ≤ d 0) (hdesc : ∀ i, 1 ≤ i → d (i + 1) < d i) (hN : d 0 < N) :
    ∀ k, euclidRowMaxDeg d k < N := by
  intro k
  match k with
  | 0 => simp [euclidRowMaxDeg]; omega
  | 1 => simp [euclidRowMaxDeg]; omega
  | m + 2 =>
    rw [euclidRowMaxDeg_exact d h01 hdesc (m + 1) (by omega)]
    omega

/-! ## Part 2: Exact Cyclic Wrap-Around Recovery Modulo `x^N - 1` Over ANY `CommRing R` -/

section CyclicPoly

variable {R : Type u} [CommRing R]

/-- Polynomial represented as coefficient stream `Nat → R`. -/
abbrev Poly (R : Type u) := Nat → R

def polyAdd (f g : Poly R) : Poly R := fun k => f k + g k

def polyMul (f g : Poly R) : Poly R :=
  fun k => sumRange (k + 1) (fun i => f i * g (k - i))

/-- Exact reduction of a degree-`< 2*N` polynomial modulo `x^N - 1`:
    for `k < N`, sums coefficients `f(k) + f(k + N)`; `0` for `k ≥ N`. -/
def reduceModXNSub1 (N : Nat) (f : Poly R) : Poly R :=
  fun k => if k < N then f k + f (k + N) else 0

/-- Exact length-`N` cyclic convolution of two degree-`< N` polynomials (computed by a single length-`N` NTT!). -/
def cycMul (N : Nat) (f g : Poly R) : Poly R :=
  fun k =>
    if k < N then
      sumRange N (fun i => f i * g (if i ≤ k then k - i else k + N - i))
    else 0

theorem reduceModXNSub1_add (N : Nat) (f g : Poly R) :
    reduceModXNSub1 N (polyAdd f g) = polyAdd (reduceModXNSub1 N f) (reduceModXNSub1 N g) := by
  funext k
  dsimp only [reduceModXNSub1, polyAdd]
  by_cases hk : k < N
  · simp only [hk, ite_true]
    rw [add_assoc, ← add_assoc (g k), add_comm (g k) (f (k + N)), add_assoc (f (k + N)), ← add_assoc]
  · simp only [hk, ite_false, add_zero]

theorem reduceModXNSub1_exact_of_deg_lt (N : Nat) (r : Poly R)
    (hdeg : ∀ k, N ≤ k → r k = 0) :
    reduceModXNSub1 N r = r := by
  funext k
  dsimp only [reduceModXNSub1]
  by_cases hk : k < N
  · simp only [hk, ite_true]
    rw [hdeg (k + N) (by omega), add_zero]
  · simp only [hk, ite_false]
    exact (hdeg k (by omega)).symm

/-- Key identity: for any two polynomials `f, g` with degree `< N`,
    length-`N` cyclic convolution `cycMul N f g` equals `reduceModXNSub1 N (polyMul f g)`! -/
theorem cycMul_eq_reduceModXNSub1_polyMul (N : Nat) (f g : Poly R)
    (hf : ∀ k, N ≤ k → f k = 0) (hg : ∀ k, N ≤ k → g k = 0) :
    cycMul N f g = reduceModXNSub1 N (polyMul f g) := by
  funext k
  dsimp only [cycMul, reduceModXNSub1, polyMul]
  by_cases hk : k < N
  · simp only [hk, ite_true]
    -- Split `sumRange N` at `k + 1`: `i ∈ 0..k` gives `polyMul f g k`, `i ∈ k+1..N-1` gives `polyMul f g (k + N)`!
    have hsplit : ∀ (a b : Nat) (h : Nat → R),
        sumRange (a + b) h = sumRange a h + sumRange b (fun t => h (a + t)) := by
      intro a b h
      induction b with
      | zero => simp [sumRange, add_zero]
      | succ b ih =>
        rw [Nat.add_succ, sumRange_succ, ih, sumRange_succ, add_assoc]
    have hL := hsplit (k + 1) (N - (k + 1)) (fun i => f i * g (if i ≤ k then k - i else k + N - i))
    rw [show (k + 1) + (N - (k + 1)) = N by omega] at hL
    rw [hL]
    congr 1
    · apply sumRange_congr
      intro i hi
      have hle : i ≤ k := by omega
      simp [hle]
    · have hR1 := hsplit (k + 1) N (fun i => f i * g (k + N - i))
      rw [show (k + 1) + N = k + N + 1 by omega] at hR1
      rw [hR1]
      have hzero1 : sumRange (k + 1) (fun i => f i * g (k + N - i)) = 0 := by
        rw [sumRange_congr (g := fun _ => (0 : R)) (fun i hi => by
          rw [hg (k + N - i) (by omega), mul_zero])]
        exact sumRange_zero_fn (k + 1)
      rw [hzero1, zero_add]
      have hR2 := hsplit (N - (k + 1)) (k + 1) (fun t => f (k + 1 + t) * g (k + N - (k + 1 + t)))
      rw [show (N - (k + 1)) + (k + 1) = N by omega] at hR2
      rw [hR2]
      have hzero2 : sumRange (k + 1) (fun t => f (k + 1 + (N - (k + 1) + t)) * g (k + N - (k + 1 + (N - (k + 1) + t)))) = 0 := by
        rw [sumRange_congr (g := fun _ => (0 : R)) (fun t _ => by
          rw [hf (k + 1 + (N - (k + 1) + t)) (by omega), zero_mul])]
        exact sumRange_zero_fn (k + 1)
      rw [hzero2, add_zero]
      apply sumRange_congr
      intro t ht
      have hnotle : ¬ (k + 1 + t ≤ k) := by omega
      simp only [hnotle, ite_false]
  · simp only [hk, ite_false]

/-- **Main Theorem (Exact Cyclic Wrap-Around Half-GCD Recovery Over ANY `CommRing R`):**
    If `m00, m01, a, b, r` all have degree `< N` and `m00 * a + m01 * b = r`,
    then length-`N` cyclic convolution recovers `r` IDENTICALLY:
      `cycMul N m00 a + cycMul N m01 b = r`,
    even when `deg(m00) + deg(a) ≥ N` and `deg(m01) + deg(b) ≥ N`!
    (Halves top-level Half-GCD NTT size and memory in both `koalabear_cico2_r8.rs` and `griffin_r9_goldilocks6.rs`!) -/
theorem cyclic_wraparound_recovery (N : Nat) (m00 m01 a b r : Poly R)
    (hm00 : ∀ k, N ≤ k → m00 k = 0)
    (hm01 : ∀ k, N ≤ k → m01 k = 0)
    (ha   : ∀ k, N ≤ k → a k = 0)
    (hb   : ∀ k, N ≤ k → b k = 0)
    (hr   : ∀ k, N ≤ k → r k = 0)
    (heq  : polyAdd (polyMul m00 a) (polyMul m01 b) = r) :
    polyAdd (cycMul N m00 a) (cycMul N m01 b) = r := by
  rw [cycMul_eq_reduceModXNSub1_polyMul N m00 a hm00 ha,
      cycMul_eq_reduceModXNSub1_polyMul N m01 b hm01 hb,
      ← reduceModXNSub1_add, heq, reduceModXNSub1_exact_of_deg_lt N r hr]

end CyclicPoly

end CryptoAlgebra

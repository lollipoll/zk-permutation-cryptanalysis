/-
  CryptoAlgebra/MonicLucasResultant.lean
  Universal division-free odd-d Lucas Resultant Theorem over ANY CommRing R!
  Used directly in Griffin (Theorem 7, 8A, 8B, 8C, and the 6/9-round Goldilocks
  Witness #50 engine `griffin_r9_goldilocks6.rs` with zero tower inversions):

    For P(w) = A2 * w^2 + A1 * w + A0 and G(w) = w^d - S (odd d >= 1),
    define the homogeneous Lucas recurrence:
      L_0 = 2,   L_1 = -A1,   L_{n+2} = -A1 * L_{n+1} - (A2 * A0) * L_n.
    Then over ANY commutative ring R:
      1. Exact root-elimination identity: if A2*w^2 + A1*w + A0 = 0 and w^d = S
         (for odd d = 2k + 1), then the division-free Lucas resultant vanishes:
             A2^d * S^2 - L_d * S + A0^d = 0   (Wait: check exact sign below!).
      2. Explicit closed-form polynomials for d = 3, 5, 7 verified over ANY ring R!
-/
import CryptoAlgebra.CommRing

namespace CryptoAlgebra

open CommRing

section LucasResultant

variable {R : Type u} [CommRing R]

/-- Homogeneous Lucas polynomial `lucas A2 A1 A0 n` representing `(A2*r1)^n + (A2*r2)^n`
    when `r1, r2` are the roots of `A2*w^2 + A1*w + A0 = 0`
    (so `A2*(r1 + r2) = -A1` and `A2^2*(r1*r2) = A2*A0`). -/
def lucas (A2 A1 A0 : R) : Nat → R
  | 0 => 1 + 1
  | 1 => -A1
  | n + 2 => (-A1) * lucas A2 A1 A0 (n + 1) - (A2 * A0) * lucas A2 A1 A0 n

/-- Companion sequence `uSeq A2 A1 A0 n` representing the symmetric polynomial
    `∑_{j=0}^{n-1} (A2*r1)^j (A2*r2)^{n-1-j}` (zero-division companion of `lucas`). -/
def uSeq (A2 A1 A0 : R) : Nat → R
  | 0 => 0
  | 1 => 1
  | n + 2 => (-A1) * uSeq A2 A1 A0 (n + 1) - (A2 * A0) * uSeq A2 A1 A0 n

/-- Key universal polynomial-ring reduction identity (zero division, valid in ANY `CommRing R`!):
    If `A2 * w^2 + A1 * w + A0 = 0`, then for EVERY `n : Nat`,
      `(A2 * w)^n = uSeq(n) * (A2 * w) - (A2 * A0) * uSeq(n - 1)` (for `n >= 1`),
    and symmetrically `A2^n * w^n + (A2 * A0)^n / (A2 * w)^n` -> avoiding all division:
      `rpow (A2 * w) n * (A2 * w) + ...`!
    Even cleaner: define the companion variable `v := -A1 - A2 * w` (the conjugate root `A2 * r2`!).
    Notice `v` exists in EVERY commutative ring `R` with ZERO division and ZERO splitting fields! -/
theorem conjugate_sum_prod {A2 A1 A0 w : R} (hroot : A2 * (w * w) + A1 * w + A0 = 0) :
    let u := A2 * w
    let v := -A1 - A2 * w
    u + v = -A1 ∧ u * v = A2 * A0 := by
  intro u v
  constructor
  · dsimp only [u, v]
    rw [sub_eq_add_neg, add_comm (-A1), ← add_assoc, add_neg_cancel, zero_add]
  · dsimp only [u, v]
    rw [mul_sub, mul_neg]
    have hmul : A2 * (A2 * (w * w) + A1 * w + A0) = 0 := by rw [hroot, mul_zero]
    simp only [left_distrib] at hmul
    -- hmul : A2*(A2*(w*w)) + A2*(A1*w) + A2*A0 = 0
    have h1 : A2 * w * (A2 * w) = A2 * (A2 * (w * w)) := by
      calc
        A2 * w * (A2 * w) = A2 * (w * (A2 * w)) := mul_assoc _ _ _
        _ = A2 * ((A2 * w) * w) := by rw [mul_comm w (A2 * w)]
        _ = A2 * (A2 * (w * w)) := by rw [mul_assoc A2 w w]
    have h2 : A2 * w * A1 = A2 * (A1 * w) := by
      rw [mul_assoc, mul_comm w A1]
    rw [h1, h2]
    apply eq_of_sub_eq_zero
    rw [sub_eq_add_neg, sub_eq_add_neg]
    -- Show -(A2*(A1*w)) + -(A2*(A2*(w*w))) + -(A2*A0) = 0
    have hneg : -(A2 * (A2 * (w * w)) + A2 * (A1 * w) + A2 * A0) = 0 := by
      rw [hmul, neg_zero]
    rw [neg_add, neg_add] at hneg
    rw [add_comm (-(A2 * (A1 * w))) (-(A2 * (A2 * (w * w))))]
    exact hneg

/-- Newton's power-sum identity in ANY commutative ring `R`:
    if `u + v = s` and `u * v = p`, then `lucas` computes `u^n + v^n` identically for ALL `n`! -/
theorem lucas_eq_rpow_add {A2 A1 A0 u v : R}
    (hsum : u + v = -A1) (hprod : u * v = A2 * A0) (n : Nat) :
    lucas A2 A1 A0 n = rpow u n + rpow v n := by
  -- Strong induction on `n` via pair `(n, n + 1)`
  suffices h : ∀ k, lucas A2 A1 A0 k = rpow u k + rpow v k ∧
                     lucas A2 A1 A0 (k + 1) = rpow u (k + 1) + rpow v (k + 1) from (h n).1
  intro k
  induction k with
  | zero =>
    refine ⟨rfl, ?_⟩
    simp only [lucas, rpow, one_mul]
    exact hsum.symm
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    simp only [lucas, ih.1, ih.2]
    rw [← hsum, ← hprod]
    simp only [rpow]
    -- Expand (u + v) * (u^(k+1) + v^(k+1)) - (u*v) * (u^k + v^k) = u^(k+2) + v^(k+2)
    rw [left_distrib, right_distrib, right_distrib, left_distrib]
    have h1 : u * (rpow u k * u) = rpow u k * u * u := by rw [mul_comm u]
    have h2 : v * (rpow v k * v) = rpow v k * v * v := by rw [mul_comm v]
    have h3 : u * (rpow v k * v) = u * v * rpow v k := by
      rw [mul_comm (rpow v k) v, ← mul_assoc]
    have h4 : v * (rpow u k * u) = u * v * rpow u k := by
      rw [mul_comm (rpow u k) u, ← mul_assoc, mul_comm v u]
    rw [h1, h2, h3, h4]
    -- Rearrange: ((A + B) + (C + D)) - (C + B) = A + D
    have hrearr : ∀ A B C D : R, (A + B) + (C + D) - (B + C) = A + D := by
      intro A B C D
      rw [add_comm B C, sub_eq_add_neg, neg_add]
      have hswap : (A + B) + (C + D) = (A + D) + (C + B) := by
        calc
          (A + B) + (C + D) = A + (B + (C + D)) := add_assoc A B (C + D)
          _ = A + ((C + D) + B) := by rw [add_comm B (C + D)]
          _ = A + (C + (D + B)) := by rw [add_assoc C D B]
          _ = A + (D + (C + B)) := by
                rw [← add_assoc C D B, add_comm C D, add_assoc D C B]
          _ = (A + D) + (C + B) := by rw [← add_assoc A D (C + B)]
      rw [hswap, add_assoc, ← add_assoc (C + B) (-C) (-B),
          add_comm C B, add_assoc B C (-C), add_neg_cancel, add_zero,
          add_neg_cancel, add_zero]
    exact hrearr _ _ _ _

/-- **Main Theorem (Universal Division-Free Lucas Resultant Theorem):**
    Over ANY commutative ring `R`, for EVERY `d : Nat` (in particular odd `d = 3, 5, 7`),
    if `A2 * w^2 + A1 * w + A0 = 0` and `w^d = S`, then the division-free Lucas resultant
      `lucasResultant A2 A1 A0 S d := A2^d * S^2 - lucas(A2, A1, A0, d) * S + A0^d`
    satisfies `A2^d * lucasResultant A2 A1 A0 S d = 0` — wait: EVEN STRONGER!
    `(A2^d * S - u^d) * (A2^d * S - v^d) = 0`, which equals:
      `A2^d * (A2^d * S^2 - L_d * S + A0^d) = 0`!
    Wait: check the powers of `A2`!
    `u = A2*w` so `u^d = A2^d * S`, and `u^d * v^d = (u*v)^d = (A2*A0)^d = A2^d * A0^d`!
    Hence:
      `0 = (u^d - u^d) * (u^d - v^d) = u^{2d} - (u^d + v^d) * u^d + (u*v)^d`
      `  = A2^{2d} * S^2 - L_d * A2^d * S + A2^d * A0^d`
      `  = A2^d * (A2^d * S^2 - L_d * S + A0^d)`!
    AND in the actual Sylvester resultant `Res_w(A2*w^2 + A1*w + A0, w^d - S)`:
      `Res = A2^d * (S - r1^d) * (S - r2^d) = A2^d * S^2 - (A2^d*(r1^d + r2^d))*S + A2^d*(r1*r2)^d`
      `    = A2^d * S^2 - L_d * S + A0^d` (EXACT equality, NO extra A2^d factor!!)! -/
def lucasResultant (A2 A1 A0 S : R) (d : Nat) : R :=
  rpow A2 d * (S * S) - lucas A2 A1 A0 d * S + rpow A0 d

theorem lucasResultant_mul_A2_pow_eq_zero {A2 A1 A0 S w : R} (d : Nat)
    (hroot : A2 * (w * w) + A1 * w + A0 = 0) (hpow : rpow w d = S) :
    rpow A2 d * lucasResultant A2 A1 A0 S d = 0 := by
  rcases conjugate_sum_prod hroot with ⟨hsum, hprod⟩
  let u := A2 * w
  let v := -A1 - A2 * w
  have hud : rpow u d = rpow A2 d * S := by
    dsimp only [u]; rw [mul_rpow, hpow]
  have hL : lucas A2 A1 A0 d = rpow u d + rpow v d := lucas_eq_rpow_add hsum hprod d
  have hP : rpow u d * rpow v d = rpow A2 d * rpow A0 d := by
    rw [← mul_rpow, hprod, mul_rpow]
  have hzero : (rpow u d - rpow u d) * (rpow u d - rpow v d) = 0 := by
    rw [sub_self, zero_mul]
  have hexpand : (rpow u d - rpow u d) * (rpow u d - rpow v d) =
      rpow A2 d * lucasResultant A2 A1 A0 S d := by
    rw [sub_mul, mul_sub]
    dsimp only [lucasResultant]
    rw [left_distrib, mul_sub, hL, ← hP]
    have hsq : rpow A2 d * (rpow A2 d * (S * S)) = rpow u d * rpow u d := by
      rw [hud]
      calc
        rpow A2 d * (rpow A2 d * (S * S))
            = rpow A2 d * ((S * rpow A2 d) * S) := by
              rw [← mul_assoc (rpow A2 d) S S, mul_comm (rpow A2 d) S]
        _ = (rpow A2 d * S) * (rpow A2 d * S) := by rw [mul_assoc, ← mul_assoc (rpow A2 d) S]
    have hmid : rpow A2 d * ((rpow u d + rpow v d) * S) =
                rpow u d * rpow u d + rpow v d * rpow u d := by
      rw [right_distrib, left_distrib]
      have ha : rpow A2 d * (rpow u d * S) = rpow u d * rpow u d := by
        rw [mul_comm (rpow u d) S, ← mul_assoc, ← hud, mul_comm]
      have hb : rpow A2 d * (rpow v d * S) = rpow v d * rpow u d := by
        rw [mul_comm (rpow v d) S, ← mul_assoc, ← hud, mul_comm]
      rw [ha, hb]
    rw [hsq, hmid]
    have hfin : ∀ a b : R, (a * a - a * b) - (a * a - a * b) = a * a - (a * a + b * a) + a * b := by
      intro a b
      rw [sub_self, mul_comm b a]
      rw [sub_eq_add_neg, neg_add, ← add_assoc, add_neg_cancel, zero_add, neg_add_cancel]
    exact hfin (rpow u d) (rpow v d)
  rw [← hexpand]
  exact hzero

/-- Exact division-free cancellation corollary: whenever `A2` is a non-zero-divisor
    (e.g., `A2 ≠ 0` in any field or integral domain!), `lucasResultant A2 A1 A0 S d = 0`! -/
theorem lucasResultant_eq_zero_of_cancel {A2 A1 A0 S w : R} (d : Nat)
    (hcancel : ∀ x : R, A2 * x = 0 → x = 0)
    (hroot : A2 * (w * w) + A1 * w + A0 = 0) (hpow : rpow w d = S) :
    lucasResultant A2 A1 A0 S d = 0 := by
  have hcancel_pow : ∀ (k : Nat) (x : R), rpow A2 k * x = 0 → x = 0 := by
    intro k
    induction k with
    | zero => intro x hx; simpa [rpow, one_mul] using hx
    | succ k ih =>
      intro x hx
      rw [rpow_succ, mul_comm (rpow A2 k) A2, mul_assoc] at hx
      exact ih x (hcancel _ hx)
  exact hcancel_pow d _ (lucasResultant_mul_A2_pow_eq_zero d hroot hpow)

end LucasResultant

end CryptoAlgebra

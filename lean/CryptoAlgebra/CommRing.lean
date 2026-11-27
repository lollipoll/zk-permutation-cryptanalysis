/-
  CryptoAlgebra/CommRing.lean
  Zero-dependency commutative ring, integral domain, power, and finite-sum
  primitives (pure Lean 4.36.0 stdlib, zero Mathlib).
-/

namespace CryptoAlgebra

/-- Minimal commutative ring typeclass (covers F_p, Z, Q, polynomial rings, and towers). -/
class CommRing (R : Type u) extends Add R, Sub R, Neg R, Mul R, Zero R, One R where
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  add_comm : ∀ a b : R, a + b = b + a
  zero_add : ∀ a : R, 0 + a = a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  mul_comm : ∀ a b : R, a * b = b * a
  one_mul : ∀ a : R, 1 * a = a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c

namespace CommRing

variable {R : Type u} [CommRing R]

theorem add_zero (a : R) : a + 0 = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : R) : -a + a = 0 := by
  rw [add_comm, add_neg_cancel]

theorem add_neg_cancel_right (a b : R) : a + b + (-b) = a := by
  rw [add_assoc, add_neg_cancel, add_zero]

theorem neg_add_cancel_left (a b : R) : -a + (a + b) = b := by
  rw [← add_assoc, neg_add_cancel, zero_add]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => -a + x) h
  simpa [neg_add_cancel_left] using h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_zero : -(0 : R) = 0 := by
  apply add_left_cancel (a := (0 : R))
  rw [add_neg_cancel, add_zero]

theorem neg_neg (a : R) : -(-a) = a := by
  apply add_left_cancel (a := -a)
  rw [add_neg_cancel, neg_add_cancel]

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply add_left_cancel (a := a + b)
  rw [add_neg_cancel]
  symm
  calc
    (a + b) + (-a + -b) = a + (b + (-b + -a)) := by rw [add_assoc, add_comm (-a) (-b)]
    _ = a + ((b + -b) + -a) := by rw [← add_assoc b (-b) (-a)]
    _ = a + (0 + -a) := by rw [add_neg_cancel]
    _ = a + -a := by rw [zero_add]
    _ = 0 := add_neg_cancel a

theorem mul_one (a : R) : a * 1 = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_zero (a : R) : a * 0 = 0 := by
  apply add_left_cancel (a := a * 0)
  rw [← left_distrib, add_zero, add_zero]

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  apply add_left_cancel (a := a * b)
  rw [← left_distrib, add_neg_cancel, mul_zero, add_neg_cancel]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg, ← sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul, ← sub_eq_add_neg]

theorem sub_self (a : R) : a - a = 0 := by
  rw [sub_eq_add_neg, add_neg_cancel]

theorem sub_zero (a : R) : a - 0 = a := by
  rw [sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : R) : 0 - a = -a := by
  rw [sub_eq_add_neg, zero_add]

theorem add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_neg_cancel_right]

theorem sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem eq_of_sub_eq_zero {a b : R} (h : a - b = 0) : a = b := by
  have h1 := congrArg (fun x => x + b) h
  simpa [sub_add_cancel, zero_add] using h1

theorem sub_eq_zero_of_eq {a b : R} (h : a = b) : a - b = 0 := by
  rw [h, sub_self]

/-- Natural-number power `x^n` in any `CommRing`. -/
def rpow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => rpow x n * x

theorem rpow_zero (x : R) : rpow x 0 = 1 := rfl
theorem rpow_one (x : R) : rpow x 1 = x := by simp [rpow, one_mul]
theorem rpow_succ (x : R) (n : Nat) : rpow x (n + 1) = rpow x n * x := rfl

theorem rpow_add (x : R) (m n : Nat) : rpow x (m + n) = rpow x m * rpow x n := by
  induction n with
  | zero => simp [rpow, mul_one]
  | succ n ih =>
    rw [Nat.add_succ, rpow_succ, ih, rpow_succ, mul_assoc]

theorem rpow_mul (x : R) (m n : Nat) : rpow x (m * n) = rpow (rpow x m) n := by
  induction n with
  | zero => simp [rpow]
  | succ n ih =>
    rw [Nat.mul_succ, rpow_add, ih, rpow_succ]

theorem mul_rpow (x y : R) (n : Nat) : rpow (x * y) n = rpow x n * rpow y n := by
  induction n with
  | zero => simp [rpow, one_mul]
  | succ n ih =>
    simp only [rpow, ih]
    calc
      (rpow x n * rpow y n) * (x * y)
          = rpow x n * (rpow y n * (x * y)) := mul_assoc _ _ _
      _ = rpow x n * ((x * rpow y n) * y) := by rw [← mul_assoc (rpow y n) x y, mul_comm (rpow y n) x]
      _ = rpow x n * (x * (rpow y n * y)) := by rw [mul_assoc x (rpow y n) y]
      _ = (rpow x n * x) * (rpow y n * y) := by rw [← mul_assoc]

theorem one_rpow (n : Nat) : rpow (1 : R) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rpow, ih, one_mul]

theorem zero_rpow {n : Nat} (hn : 0 < n) : rpow (0 : R) n = 0 := by
  cases n with
  | zero => cases hn
  | succ k => simp [rpow, mul_zero]

theorem neg_rpow_odd (x : R) (k : Nat) : rpow (-x) (2 * k + 1) = -(rpow x (2 * k + 1)) := by
  induction k with
  | zero =>
    change rpow (-x) 1 = -(rpow x 1)
    rw [rpow_one, rpow_one]
  | succ k ih =>
    have h1 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [h1, rpow_add (-x) (2 * k + 1) 2, rpow_add x (2 * k + 1) 2, ih]
    have hsq : rpow (-x) 2 = rpow x 2 := by
      simp only [rpow, one_mul, neg_mul_neg]
    rw [hsq, neg_mul]

/-- Finite sum `∑_{i=0}^{n-1} f(i)` in any `CommRing`. -/
def sumRange (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | k + 1 => sumRange k f + f k

theorem sumRange_zero (f : Nat → R) : sumRange 0 f = 0 := rfl
theorem sumRange_succ (n : Nat) (f : Nat → R) : sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumRange_add (n : Nat) (f g : Nat → R) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp [sumRange, add_zero]
  | succ k ih =>
    simp only [sumRange, ih]
    calc
      (sumRange k f + sumRange k g) + (f k + g k)
          = sumRange k f + (sumRange k g + (f k + g k)) := add_assoc _ _ _
      _ = sumRange k f + ((f k + sumRange k g) + g k) := by rw [← add_assoc (sumRange k g), add_comm (sumRange k g) (f k)]
      _ = sumRange k f + (f k + (sumRange k g + g k)) := by rw [add_assoc (f k)]
      _ = (sumRange k f + f k) + (sumRange k g + g k) := by rw [← add_assoc]

theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, ih, add_zero]

theorem mul_sumRange (c : R) (n : Nat) (f : Nat → R) :
    c * sumRange n f = sumRange n (fun i => c * f i) := by
  induction n with
  | zero => simp [sumRange, mul_zero]
  | succ k ih => simp [sumRange, left_distrib, ih]

theorem sumRange_mul (n : Nat) (f : Nat → R) (c : R) :
    sumRange n f * c = sumRange n (fun i => f i * c) := by
  rw [mul_comm, mul_sumRange]
  apply sumRange_congr; intro i _; exact mul_comm _ _

theorem sumRange_comm (m n : Nat) (f : Nat → Nat → R) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumRange]
    symm
    exact sumRange_zero_fn n
  | succ m ih =>
    simp only [sumRange, ih]
    rw [← sumRange_add]

theorem sumRange_split_single (n a : Nat) (ha : a < n) (v : R) :
    sumRange n (fun i => if i = a then v else 0) = v := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumRange]
    by_cases hka : k = a
    · subst hka
      have hprev : sumRange k (fun i => if i = k then v else 0) = 0 := by
        rw [sumRange_congr (g := fun _ => (0 : R)) (fun i hi => by
          have hne : i ≠ k := by omega
          simp [hne])]
        exact sumRange_zero_fn k
      simp [hprev, zero_add]
    · have hlt : a < k := by omega
      simp [hka, add_zero, ih hlt]

theorem sumRange_natCast (n : Nat) (c : R) :
    sumRange n (fun _ => c) = sumRange n (fun _ => (1 : R)) * c := by
  rw [sumRange_mul]
  apply sumRange_congr; intro _ _; exact (one_mul c).symm

/-- Natural-number embedding `natCast n : R`. -/
def natCast : Nat → R
  | 0 => 0
  | n + 1 => natCast n + 1

theorem sumRange_ones (n : Nat) : sumRange n (fun _ => (1 : R)) = natCast n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumRange, natCast, ih]

end CommRing

/-- Concrete `CommRing` instance for `Int` (verifies non-vacuousness). -/
instance : CommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  sub_eq_add_neg := fun _ _ => Int.sub_eq_add_neg
  mul_assoc := Int.mul_assoc
  mul_comm := Int.mul_comm
  one_mul := Int.one_mul
  left_distrib := Int.mul_add

end CryptoAlgebra

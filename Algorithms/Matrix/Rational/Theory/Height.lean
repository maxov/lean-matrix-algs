import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity
import Mathlib.Data.Rat.Cast.Order

/-! Uniform numerator and denominator bounds for the rational operations
used in separation and Gram factorization. -/

namespace MatrixAlgorithms.Rational

/-- A common bound on the absolute numerator and the positive denominator. -/
def Small (q : ℚ) (B : ℕ) : Prop := q.num.natAbs ≤ B ∧ q.den ≤ B

/-- Reducing a fraction cannot increase either absolute value. -/
theorem small_frac (a b : ℤ) {B : ℕ} (hb : b ≠ 0)
    (ha' : a.natAbs ≤ B) (hb' : b.natAbs ≤ B) : Small ((a : ℚ) / b) B := by
  obtain ⟨c, h₁, h₂⟩ := Rat.num_den_mk hb (Rat.divInt_eq_div a b).symm
  have hc : 0 < c.natAbs := Int.natAbs_pos.mpr (by
    intro hz
    exact hb (h₂.trans (by rw [hz, zero_mul])))
  rw [h₁, Int.natAbs_mul] at ha'
  rw [h₂, Int.natAbs_mul, Int.natAbs_natCast] at hb'
  exact ⟨(Nat.le_mul_of_pos_left _ hc).trans ha', (Nat.le_mul_of_pos_left _ hc).trans hb'⟩

/-- Dividing two bounded fractions requires at most the products of their
numerator and denominator bounds. -/
theorem small_div {a b : ℚ} {B : ℕ} (ha : Small a B) (hb : Small b B) (hne : b ≠ 0) :
    Small (a / b) (B * B) := by
  rw [← Rat.num_divInt_den a, ← Rat.num_divInt_den b, Rat.divInt_div_divInt, Rat.divInt_eq_div]
  refine small_frac _ _ (mul_ne_zero (Int.natCast_ne_zero.mpr a.den_nz)
    (Rat.num_ne_zero.mpr hne)) ?_ ?_
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul ha.1 hb.2
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul ha.2 hb.1

variable {B C b : ℕ} {x y : ℚ}

theorem Small.mono (hx : Small x B) (h : B ≤ C) : Small x C :=
  ⟨hx.1.trans h,hx.2.trans h⟩

theorem Small.add (hx : Small x (2^b)) (hy : Small y (2^b)) :
    Small (x+y) (2^(b+b+1)) := by
  rw [← Rat.num_divInt_den x,← Rat.num_divInt_den y,Rat.divInt_add_divInt _ _
    (Int.natCast_ne_zero.mpr x.den_ne_zero) (Int.natCast_ne_zero.mpr y.den_ne_zero),
    Rat.divInt_eq_div,pow_succ,pow_add]
  refine small_frac _ _ (mul_ne_zero (Int.natCast_ne_zero.mpr x.den_ne_zero)
    (Int.natCast_ne_zero.mpr y.den_ne_zero)) ?_ ?_
  · apply le_trans (Int.natAbs_add_le ..)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.mul_two]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (Nat.mul_le_mul hy.1 hx.2)
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.mul_two]
    exact (Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_add_right ..)

theorem Small.neg (hx : Small x B) : Small (-x) B := by
  simpa [Small] using hx

theorem Small.le (hx : Small x B) : x ≤ B := by
  rw [← Rat.num_div_den x,div_le_iff₀ (Nat.cast_pos.mpr x.den_pos)]
  have h : x.num ≤ (B:ℤ) := by have := hx.1; omega
  exact (show (x.num : ℚ) ≤ B by exact_mod_cast h).trans
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast x.den_pos))

theorem Small.ratio (hx : Small x B) (hy : Small y B) : x/y ≤ ((B*B : ℕ) : ℚ) := by
  by_cases h : y = 0
  · rw [h,div_zero]; positivity
  exact (small_div hx hy h).le

theorem Small.mul (hx : Small x B) (hy : Small y C) : Small (x*y) (B*C) := by
  rw [← Rat.num_divInt_den x,← Rat.num_divInt_den y,Rat.divInt_mul_divInt,Rat.divInt_eq_div]
  refine small_frac _ _ (mul_ne_zero (Int.natCast_ne_zero.mpr x.den_ne_zero)
    (Int.natCast_ne_zero.mpr y.den_ne_zero)) ?_ ?_
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hx.1 hy.1
  · rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.mul_le_mul hx.2 hy.2

end MatrixAlgorithms.Rational

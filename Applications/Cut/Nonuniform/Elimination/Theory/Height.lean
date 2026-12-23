import Applications.Cut.Nonuniform.Elimination.Theory.PivotSize

/-! Numerator and denominator bounds for the rational pivot expansion. -/

namespace SC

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

/-- The product underlying the digit count is at most `4 ^ (2 * k)`. -/
theorem digits_of_small {a : ℚ} {k : ℕ} (ha : Small a⁻¹ (2^k * 2^k)) :
    pivotDigits a ≤ 2*k + 1 := by
  have hpow : (2^k * 2^k) * (2^k * 2^k) = (4 : ℕ) ^ (2*k) := by
    rw [← pow_add, ← pow_add, show (4 : ℕ) = 2^2 by decide, ← pow_mul]
    congr 1
    omega
  have h := Nat.log_mono_right (b := 4) ((Nat.mul_le_mul ha.1 ha.2).trans_eq hpow)
  rw [Nat.log_pow (by decide : 1 < 4)] at h
  exact Nat.add_le_add_right h 1

end SC

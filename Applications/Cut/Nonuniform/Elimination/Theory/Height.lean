import Applications.Cut.Nonuniform.Elimination.Theory.PivotSize
import Algorithms.Matrix.Rational.Theory.Height

namespace SC
export MatrixAlgorithms.Rational (Small small_frac small_div)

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

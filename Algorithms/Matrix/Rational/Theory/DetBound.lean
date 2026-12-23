import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-! A uniform elementary height bound for integer determinants. -/
namespace MatrixAlgorithms.Rational

variable {I : Type} [Fintype I] [DecidableEq I]

theorem integer_det_size (A : Matrix I I ℤ) {b n : ℕ} (hn : Fintype.card I ≤ n)
    (hb : ∀ i j, (A i j).natAbs ≤ 2 ^ b) : A.det.natAbs ≤ 2^((n+b)*n) := by
  let m := Fintype.card I
  have ht : A.det.natAbs ≤ m.factorial * (2^b)^m := by
    rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_pow, Nat.cast_ofNat, ← nsmul_eq_mul]
    apply Matrix.det_le (abv := AbsoluteValue.abs)
    intro i j
    simpa only [AbsoluteValue.abs_apply, Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat]
      using (Nat.cast_le (α := ℤ)).mpr (hb i j)
  calc
    _ ≤ m.factorial * (2^b)^m := ht
    _ ≤ (2^n)^m * (2^b)^m := Nat.mul_le_mul_right _
      ((Nat.factorial_le_pow m).trans (Nat.pow_le_pow_left (hn.trans Nat.lt_two_pow_self.le) m))
    _ = 2^((n+b)*m) := by rw [← mul_pow, ← pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hn)

end MatrixAlgorithms.Rational

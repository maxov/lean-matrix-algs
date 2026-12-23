import Applications.Cut.Nonuniform.Embedding.Theory.Base

/-!
An executable rational weight for each positive scale. For `r = a / b`, rounding
the square root of `a * b` down to an integer loses at most a factor of two.
-/

namespace SC

/-- The integer square root of the numerator-denominator product, divided by
the denominator. Only positive scales are used. -/
def scaleWeight (r : ℚ) : ℚ :=
  (Nat.sqrt (r.num.natAbs * r.den) : ℚ) / r.den

theorem scaleWeight_spec (r : ℚ) (hr : 0 < r) :
    Real.sqrt (r : ℝ) / 2 ≤ (scaleWeight r : ℝ) ∧
    (scaleWeight r : ℝ) ≤ Real.sqrt (r : ℝ) := by
  let n := r.num.natAbs * r.den
  have hn : 0 < n := Nat.mul_pos
    (Int.natAbs_pos.mpr (Rat.num_pos.mpr hr).ne') r.den_pos
  have hs : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
  have hupper : n ≤ (2 * n.sqrt)^2 :=
    (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left (by omega) 2)
  have hd : 0 < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
  have hw : (scaleWeight r : ℝ) = (n.sqrt : ℝ) / r.den := by
    simp only [scaleWeight, Rat.cast_div, Rat.cast_natCast, n]
  have he : (r : ℝ) = (n : ℝ) / (r.den : ℝ)^2 := by
    have hnum : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hr).le]
    calc
      (r : ℝ) = (r.num : ℝ) / r.den := by
        simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
          congrArg (fun q : ℚ => (q : ℝ)) (Rat.num_div_den r).symm
      _ = _ := by
        rw [show n = r.num.natAbs * r.den from rfl, Nat.cast_mul, hnum]
        field_simp
  rw [hw, he]
  constructor
  · rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2), Real.sqrt_le_iff,
      ← mul_div_assoc, div_pow]
    refine ⟨by positivity, div_le_div_of_nonneg_right ?_ (sq_nonneg _)⟩
    exact_mod_cast hupper
  · apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Nat.sqrt_le' n

end SC

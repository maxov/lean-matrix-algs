import Applications.Discrepancy.Rounding.Theory.Motion.Data

/-! The search height depends on the scale and exponent.
Neither a coordinate nor a velocity denominator affects this bound. -/
namespace MatrixDiscrepancy.Algorithm.Motion
open StepCount
noncomputable section

variable {n w k i B : ℕ} {x r h u z : ℚ}

variable (a : Velocity)

theorem small (k : ℕ) : 0 < dt k ∧ dt k ≤ 1 := by
  exact ⟨by unfold dt; positivity,one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 1)
    (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)) |>.trans (by norm_num)⟩

theorem mass_bound : 0 ≤ mass a.r a.h a.u ∧ mass a.r a.h a.u ≤ a.r+4 := by
  have hr := a.pos
  have pos : 0 < a.r := by linarith
  have sh : a.h^2 ≤ 1 := by nlinarith [abs_le.mp a.hx]
  have su : a.u^2 ≤ 1 := by nlinarith [abs_le.mp a.hu]
  unfold mass
  refine ⟨by positivity,add_le_add (mul_le_of_le_one_right pos.le sh) ?_⟩
  rw [div_le_iff₀ pos]
  linarith

theorem change_bound : |change a.k a.r a.h a.u| ≤ a.r+5 := by
  obtain ⟨lo,hi⟩ := small a.k
  obtain ⟨nonneg,upper⟩ := mass_bound a
  have le : (dt a.k)^2/24 ≤ 1 := by nlinarith
  have mul := mul_le_of_le_one_left nonneg le
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos lo,abs_of_nonneg (by positivity : 0 ≤ dt a.k^2/24*mass a.r a.h a.u)]
  linarith [mul_le_of_le_one_right lo.le a.hu]

theorem floor_bound (hz : |z| ≤ a.r+5) :
    |z*(meshDenom a.k:ℚ)+1/2| ≤ (bound a : ℚ) := by
  have hd : (1:ℚ) ≤ meshDenom a.k := by exact_mod_cast Nat.two_pow_pos _
  have le : |z| ≤ (⌈a.r⌉₊:ℚ)+5 := hz.trans (add_le_add_left (Nat.le_ceil _) _)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg (meshDenom a.k) : (0:ℚ) ≤ meshDenom a.k),abs_of_pos (by norm_num : (0:ℚ) < 1/2)]
  unfold bound mag
  push_cast
  linarith [mul_le_mul_of_nonneg_right le (by positivity : 0 ≤ (meshDenom a.k:ℚ))]

theorem sign_bound : |dt a.k*a.h| ≤ a.r+5 := by
  obtain ⟨pos,hi⟩ := small a.k
  rw [abs_mul,abs_of_pos pos]
  linarith [mul_le_of_le_one_right pos.le a.hx,a.pos]

end
end MatrixDiscrepancy.Algorithm.Motion

import Algorithms.Laplacian.Elimination.Theory.Incidence.LowDegree

/-! The square root cap absorbs the confidence logarithm into the
split graph size. Both estimates are for the same joint law. -/
namespace GraphAlgorithms.Elim.Low
open Finset
noncomputable section
variable {n m r k : ℕ} (G : Graph n m) (hr : 0 < r)

def scans (n m r k : ℕ) := 2*limit n m r + 2*scale ((m+n)*r)*levels n k

def trial (G : Graph n m) (hr : 0 < r) (f : Outcome (n+1) → ℝ) := joint (active n) (lapStart G r hr) f

theorem trial_exp (c : ℝ) (f : Outcome (n+1) → ℝ)
    (h : ∀ z, Path (active n) (lapStart G r hr) z.1 →
      f z ≤ Real.exp (c + ((z.2:ℝ)-2*limit n m r)/(2*scale ((m+n)*r)))) :
    trial G hr f ≤ Real.exp c := by
  let C := (scale ((m+n)*r):ℝ)
  have pos : 0 < C := by unfold C scale; positivity
  refine (joint_mono (g := fun z => Real.exp (c + ((z.2:ℝ)-2*z.1.draws)/(2*C))) ?_).trans
    (exponential (M := (m+n)*r) (split_size (Schur.grounded G 0 (fun _ => le_rfl)) r hr)
      _ c (fun z => by change _ ≤ Real.exp (c + (_-2*((z.1.draws:ℝ)-↑(0:ℕ)))/(2*C)); simp))
  intro z path
  refine (h z path).trans (Real.exp_le_exp.mpr ?_)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub le_rfl
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (draw_bound path)) (by norm_num))) (by positivity))

theorem mean_scans (k : ℕ) :
    trial G hr (fun z => (z.2:ℝ)) ≤ scans n m r k := by
  let C := (scale ((m+n)*r):ℝ)
  have pos : 0 < C := by unfold C scale; positivity
  let f (z : Outcome (n+1)) := (z.2:ℝ) - 2*limit n m r
  have le := trial_exp G hr 0 (fun z => f z / (2*C)) fun z _ => by
    rw [zero_add]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [Real.exp_zero] at le
  have eq : trial G hr (fun z => (z.2:ℝ)) = (2*C) *
      trial G hr (fun z => f z / (2*C)) + 2*limit n m r := by
    unfold trial
    rw [← joint_scale,← joint_const (active n) (lapStart G r hr) (2*limit n m r:ℝ),← joint_add]
    congr 1
    funext z
    rw [mul_div_cancel₀ _ (by positivity)]
    simp [f]
  rw [eq,scans,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  have one : (1:ℝ) ≤ levels n k := by exact_mod_cast levels_pos n k
  rw [add_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le.trans one) (by positivity))

theorem late (hn : 0 < n) (hk : 0 < k) :
    trial G hr (fun z => failureIndicator (z.2 ≤ scans n m r k)) ≤ 1/(k:ℝ) := by
  have pos : 0 < (scale ((m+n)*r):ℝ) := by unfold scale; positivity
  refine (trial_exp G hr (-(levels n k:ℝ)) _ ?_).trans ?_
  · intro z _
    unfold failureIndicator
    split
    · exact (Real.exp_pos _).le
    next bad =>
      apply Real.one_le_exp
      rw [add_comm,← sub_eq_add_neg,sub_nonneg,le_div_iff₀ (by positivity)]
      have le : (scans n m r k:ℝ) ≤ z.2 := Nat.cast_le.mpr (not_le.mp bad).le
      unfold scans at le
      push_cast at le
      linarith
  rw [Real.exp_neg,← one_div]
  refine one_div_le_one_div_of_le (by positivity) (le_trans ?_ (levels_exp n k))
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ 2*n by omega))

theorem scale_bound {M : ℕ} (big : levels n k ^ 2 ≤ M) : scale M * levels n k ≤ 12*M := by
  have le : levels n k ≤ M.sqrt := Nat.le_sqrt.mpr (by rwa [← sq])
  have one := levels_pos n k
  have sqr := Nat.sqrt_le M
  unfold scale
  nlinarith [Nat.mul_le_mul_left M.sqrt le,Nat.mul_le_mul_left M.sqrt (one.trans_le le)]

end
end GraphAlgorithms.Elim.Low

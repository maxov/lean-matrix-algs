module

public import AlgorithmMath.Foundations.Probability.Consumption
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform and weighted sampling share the same finite-prefix contract.
Zero weights are allowed provided that the total weight is positive. -/
@[expose] public section
namespace RAMLib.Random
open Finset
noncomputable section
variable {d : ℕ}

def uniform (hd : 0 < d) : Partition (Fin d) where
  bin i := ⟨point i, edge i,(unit i).1,(point_lt i).le,edge_le i⟩
  total := by
    have h : ∀ i : Fin d, edge i - point i = 1/(d:ℝ) := by
      intro i
      unfold edge point
      ring
    simp [Bin.width,h,ne_of_gt hd]
  select u := ⟨⌊u.val*d⌋₊,(Nat.floor_lt (mul_nonneg u.property.1 (Nat.cast_nonneg _))).mpr
    (mul_lt_of_lt_one_left (by positivity) u.property.2)⟩
  correct u i := by
    have h : (0:ℝ) < d := by positivity
    simp only [Fin.ext_iff,Bin.Holds,point,edge,div_le_iff₀ h,lt_div_iff₀ h]
    exact Nat.floor_eq_iff (mul_nonneg u.property.1 h.le)

theorem uniform_width (hd : 0 < d) (i : Fin d) :
    ((uniform hd).bin i).width = 1/(d:ℝ) := by
  change edge i - point i = _
  unfold edge point
  ring

def cumulative (v : Fin d → ℝ) (j : ℕ) := ∑ i : Fin d, if i.val < j then v i else 0

theorem cumulative_step (v : Fin d → ℝ) (i : Fin d) :
    cumulative v (i.val+1) = cumulative v i.val + v i := by
  have eq (j : Fin d) : (if j.val < i.val+1 then v j else 0) =
      (if j.val < i.val then v j else 0) + (if j = i then v j else 0) := by
    split_ifs <;> first | omega | simp
  simp only [cumulative,eq,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]

theorem cumulative_mono {v : Fin d → ℝ} (nn : ∀ i, 0 ≤ v i) : Monotone (cumulative v) := by
  intro i j h
  refine sum_le_sum fun k _ => ?_
  split_ifs <;> first | exact le_rfl | exact nn k | omega

variable (v : Fin d → ℝ) (nn : ∀ i, 0 ≤ v i) (pos : 0 < ∑ i, v i)

def weightBin (nn : ∀ i, 0 ≤ v i) (pos : 0 < ∑ i, v i) (i : Fin d) : Bin where
  lo := cumulative v i.val / ∑ j, v j
  hi := cumulative v (i.val+1) / ∑ j, v j
  left := div_nonneg (sum_nonneg fun j _ => by split; exact nn j; simp) pos.le
  valid := div_le_div_of_nonneg_right (cumulative_mono nn (Nat.le_succ _)) pos.le
  right := (div_le_one pos).mpr ((cumulative_mono nn i.isLt).trans_eq (by simp [cumulative]))

include nn pos in
theorem locate (u : Set.Ico (0:ℝ) 1) :
    ∃ i : Fin d, (weightBin v nn pos i).Holds u.val := by
  have ex : ∃ j, u.val*(∑ i, v i) < cumulative v j :=
    ⟨d,by simpa [cumulative] using mul_lt_of_lt_one_left pos u.property.2⟩
  let j := Nat.find ex
  have high : u.val*(∑ i, v i) < cumulative v j := Nat.find_spec ex
  have le : j ≤ d := Nat.find_min' ex (by
    simpa [cumulative] using mul_lt_of_lt_one_left pos u.property.2)
  have nz : j ≠ 0 := fun h => (mul_nonneg u.property.1 pos.le).not_gt
    (by simpa [h,cumulative] using high)
  refine ⟨⟨j-1,by omega⟩,(div_le_iff₀ pos).mpr (not_lt.mp (Nat.find_min ex
    (show j-1 < j by omega))),(lt_div_iff₀ pos).mpr ?_⟩
  simpa only [show j-1+1 = j by omega] using high

theorem weight_width (i : Fin d) :
    (weightBin v nn pos i).width = v i / ∑ j, v j := by
  unfold Bin.width weightBin
  simp only [cumulative_step,add_div,add_sub_cancel_left]

def weighted (nn : ∀ i, 0 ≤ v i) (pos : 0 < ∑ i, v i) : Partition (Fin d) where
  bin := weightBin v nn pos
  total := by simp only [weight_width,← sum_div,div_self pos.ne']
  select u := (locate v nn pos u).choose
  correct u i := by
    have h := (locate v nn pos u).choose_spec
    refine ⟨fun e => e ▸ h,fun g => ?_⟩
    have le (a b : Fin d) (x : (weightBin v nn pos a).Holds u.val)
        (y : (weightBin v nn pos b).Holds u.val) : a ≤ b := by
      by_contra! lt
      exact x.1.not_gt (y.2.trans_le (div_le_div_of_nonneg_right
        (cumulative_mono nn lt) pos.le))
    exact le_antisymm (le _ _ h g) (le _ _ g h)

theorem weighted_width (i : Fin d) :
    ((weighted v nn pos).bin i).width = v i / ∑ j, v j := weight_width v nn pos i

end
end RAMLib.Random

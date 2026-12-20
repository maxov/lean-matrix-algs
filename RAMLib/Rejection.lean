module

public import CslibFrontier.Languages.Probabilistic.Expect
public import CslibFrontier.Languages.Probabilistic.RejectionSampling

/-! Exact consumption on a supplied tape, using Frontier's capped block decoder. -/

@[expose] public section

namespace RAMLib.Tape
open Cslib Cslib.Probability
open scoped ENNReal
variable {α : Type} (s : BlockRejectionSpec α)

/-- Include the accepting block, if any. -/
def blocks : ℕ → List Bool → ℕ
  | 0, _ => 0
  | k+1, l => match s.attempt (l.take s.width) with
    | some _ => 1
    | none => blocks k (l.drop s.width) + 1

theorem blocks_le (k : ℕ) (l : List Bool) : blocks s k l ≤ k := by
  induction k generalizing l with
  | zero => exact le_rfl
  | succ k ih =>
    rw [blocks]
    split
    · omega
    · exact Nat.succ_le_succ (ih _)

theorem blocks_next (k : ℕ) (l : List Bool) :
    blocks s (k+1) l = blocks s k l + (s.decodeTrials k l).isNone.toNat := by
  induction k generalizing l with
  | zero => simp only [blocks]; split <;> rfl
  | succ k ih =>
    conv_lhs => rw [blocks]
    conv_rhs => rw [blocks,s.decodeTrials_succ]
    cases s.attempt (l.take s.width) with
    | some => rfl
    | none => simp only [ih]; omega

/-- Agreement through the last bit actually consumed suffices. -/
theorem prefix_eq (k : ℕ) (l r : List Bool)
    (same : l.take (blocks s k l * s.width) = r.take (blocks s k l * s.width)) :
    blocks s k l = blocks s k r ∧ s.decodeTrials k l = s.decodeTrials k r := by
  induction k generalizing l r with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have le : s.width ≤ blocks s (k+1) l * s.width := by
      rw [blocks]; split <;> simp [Nat.succ_mul]
    have front := congrArg (List.take s.width) same
    simp only [List.take_take, Nat.min_eq_left le] at front
    rw [blocks,blocks,s.decodeTrials_succ,s.decodeTrials_succ,← front]
    cases h : s.attempt (l.take s.width) with
    | some => exact ⟨rfl,rfl⟩
    | none =>
      have back := congrArg (List.drop s.width) same
      simp only [blocks,h,List.drop_take,Nat.succ_mul,Nat.add_sub_cancel] at back
      have res := ih _ _ back
      exact ⟨congrArg Nat.succ res.1,res.2⟩

variable {m : ProbComp (List Bool)} {n : ℕ}

theorem law (fair : m.eval = BitString.uniformList n)
    {k : ℕ} (le : k * s.width ≤ n) :
    m.eval.map (s.decodeTrials k) = s.runTrials k := by
  rw [fair,BlockRejectionSpec.runTrials,← BitString.uniformList_take le,
    PMF.map_comp,Function.comp_def]
  simp only [s.decodeTrials_take]

theorem mean_blocks (fair : m.eval = BitString.uniformList n)
    {k : ℕ} (le : k * s.width ≤ n) :
    m.expect (fun l => (blocks s k l : ℝ≥0∞)) =
      ∑ i ∈ Finset.range k, s.rejectProb ^ i := by
  classical
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    have shorter : k * s.width ≤ n := (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans le
    simp only [blocks_next, Nat.cast_add, ProbComp.expect_add, ih shorter,
      Finset.sum_range_succ]
    congr 1
    rw [← s.runTrials_none, ← law s fair shorter, PMF.map_apply, ProbComp.expect]
    apply tsum_congr
    intro l
    cases s.decodeTrials k l <;> simp

theorem mean_le_two (fair : m.eval = BitString.uniformList n)
    {k : ℕ} (le : k * s.width ≤ n) (reject : s.rejectProb ≤ 1/2) :
    m.expect (fun l => (blocks s k l : ℝ≥0∞)) ≤ 2 := by
  rw [mean_blocks s fair le]
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (show ∑ i ∈ Finset.range k, (1/2 : ℝ≥0∞)^i ≤ 2 from ?_)
  · exact pow_le_pow_left reject i
  · clear le
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ',pow_zero]
      simp only [pow_succ,← Finset.sum_mul]
      calc
        _ ≤ 2 * (1/2 : ℝ≥0∞) + 1 := by gcongr
        _ = 2 := by rw [← mul_div_assoc, mul_one, ENNReal.div_self (by norm_num) (by simp)]
                    norm_num

end RAMLib.Tape

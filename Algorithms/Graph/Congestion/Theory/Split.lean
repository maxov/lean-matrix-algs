import Algorithms.Graph.Congestion.Theory.Potential

/-! Two local changes to a partition. Splitting all parts along a cut
controls the imbalance of a demand. Merging the cut into a single part
controls the cost of transferring the new boundary to the old one. -/

noncomputable section
namespace GraphAlgorithms.Congestion
open Finset
variable {V : Type} [DecidableEq V]

def splitKey (Q : V → V) (S : Finset V) (v : V) := (Q v, decide (v ∈ S))

def mergeKey (Q : V → V) (S : Finset V) (v : V) : Option V :=
  if v ∈ S then none else some (Q v)

variable [Fintype V] {w d : V → ℝ} {b : ℕ} {Q : V → V}

theorem potential_merge (b : ℕ) (Q : V → V) (S : Finset V) (hw : ∀ v, 0 ≤ w v) :
    potential b (mergeKey Q S) w ≤ potential b Q w + b * ∑ v ∈ S, w v := by
  rw [potential, Fintype.sum_option, add_comm]
  apply add_le_add
  · apply sum_le_sum
    intro x _
    have le : mass (mergeKey Q S) w (some x) ≤ mass Q w x := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro v hv
        by_cases h : v ∈ S <;> simp [mergeKey,h] at hv ⊢; assumption
      exact fun v _ _ => hw v
    simpa using penalty_growth b (le.trans (le_of_eq (add_zero _).symm)) (le_refl 0)
  have eq : mass (mergeKey Q S) w none = ∑ v ∈ S, w v := by
    simp [mass,mergeKey]
  rw [eq]
  simpa using penalty_growth b (x := 0) (y := ∑ v ∈ S, w v)
    (le_of_eq (zero_add _).symm) (sum_nonneg fun v _ => hw v)

theorem sum_gap (hw : ∀ v, w v = 0 ∨ 1 ≤ w v) (S : Finset V) :
    (∑ v ∈ S, w v) = 0 ∨ 1 ≤ ∑ v ∈ S, w v := by
  by_cases z : ∀ v ∈ S, w v = 0
  · exact .inl (sum_eq_zero z)
  push Not at z
  obtain ⟨v,hv,h⟩ := z
  exact .inr (((hw v).resolve_left h).trans (single_le_sum
    (f := w) (fun x _ => by have := hw x; grind) hv))

theorem potential_split (S : Finset V) (hw : ∀ v, w v = 0 ∨ 1 ≤ w v)
    (top : ∑ v, w v < 2^b) (zero : Agrees Q d 0) (small : ∀ v, |d v| ≤ w v) :
    |∑ v ∈ S, d v| ≤ 2 * (potential b Q w - potential b (splitKey Q S) w) := by
  have nn (v : V) : 0 ≤ w v := (abs_nonneg _).trans (small v)
  rw [← sum_fiberwise S Q d, potential, potential, Fintype.sum_prod_type,
    ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  let A := S.filter fun v => Q v = x
  let B := (block Q x).filter fun v => v ∉ S
  have left : (block Q x).filter (fun v => v ∈ S) = A := by
    ext; simp [A,and_comm]
  have parts (f : V → ℝ) : ∑ v ∈ A, f v + ∑ v ∈ B, f v = mass Q f x := by
    rw [← left]
    exact sum_filter_add_sum_filter_not (block Q x) (fun v => v ∈ S) f
  have eq₁ : mass (splitKey Q S) w (x,true) = ∑ v ∈ A, w v := by
    rw [← left]
    simp [mass,block,splitKey,filter_filter]
  have eq₂ : mass (splitKey Q S) w (x,false) = ∑ v ∈ B, w v := by
    simp [mass,block,splitKey,B,filter_filter]
  rw [Fintype.sum_bool,eq₁,eq₂,← parts w,← sub_sub]
  have bound (T : Finset V) : |∑ v ∈ T, d v| ≤ ∑ v ∈ T, w v :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => small v)
  refine le_trans (le_min (bound A) ?_) (penalty_split b (sum_gap hw A) (sum_gap hw B) ?_)
  · have h : ∑ v ∈ A, d v + ∑ v ∈ B, d v = 0 := by
      rw [parts]
      change ∑ v ∈ block Q x, d v = 0
      simp [zero x]
    rw [eq_neg_of_add_eq_zero_left h,abs_neg]
    exact bound B
  rw [parts]
  exact (sum_le_univ_sum_of_nonneg nn).trans_lt top

end GraphAlgorithms.Congestion

import Algorithms.Graph.Congestion.Theory.GameCut
import Algorithms.Matrix.Order.Theory.Weighted

/-! A measured split of the active vertices by a weighted median.
Ties stay on the receiving side. Only positive-weight destinations
need to be separated from the source side. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset MatrixAlgorithms.Order
variable {V : Type} [Fintype V] {w : V → ℝ}

structure ProjectionSplit (w p : V → ℝ) (a : ℝ) (L : Finset V) : Prop where
  half : 2 * (∑ v ∈ L, w v) ≤ ∑ v, w v
  separated : ∀ u ∈ L, ∀ v ∉ L, w v ≠ 0 → (p u - a)^2 ≤ (p u - p v)^2
  spread : (∑ v, w v * (p v - a)^2) ≤ 2 * ∑ v ∈ L, w v * (p v - a)^2

variable [DecidableEq V]

/-- Count key comparisons and scan visits. One pass totals the weights,
one accumulates the two moments and one emits the selected vertices. -/
def splitMeter (W : Finset V) (w p : V → ℝ) : (ℝ × Finset V) × ℕ :=
  let q := quantile p w W ((∑ v ∈ W, w v)/2)
  let a := q.1
  let f v := w v * (p v-a)^2
  let m := ∑ v ∈ W, (if p v < a then f v else 0,if a < p v then f v else 0)
  let L := if m.2 ≤ m.1 then W.filter (fun v => p v < a) else W.filter (fun v => a < p v)
  ((a,L),q.2+3*W.card)

theorem splitMeter_spec (W : Finset V) (hw : ∀ v, 0 ≤ w v) (supp : ∀ v ∉ W, w v = 0)
    (pos : 0 < ∑ v ∈ W, w v) (p : V → ℝ) :
    let ((a,L),n) := splitMeter W w p
    ProjectionSplit w p a L ∧ L ⊆ W ∧ n ≤ W.card*(orderDepth W.card+4) := by
  let D := ∑ v ∈ W, w v
  let q := quantile p w W (D/2)
  let a := q.1
  let f v := w v * (p v-a)^2
  let L := W.filter fun v => p v < a
  let R := W.filter fun v => a < p v
  have dm : D = ∑ v, w v := sum_subset (subset_univ _) fun v _ no => supp v no
  obtain ⟨lo,hi,cost⟩ := quantile_spec p w W (D/2) (fun v _ => hw v)
    (half_pos pos) (by unfold D; linarith)
  have time : q.2 + 3*W.card ≤ W.card*(orderDepth W.card+4) :=
    (Nat.add_le_add_right cost _).trans (le_of_eq (by ring))
  have left : 2 * ∑ v ∈ L, w v ≤ ∑ v, w v := by
    rw [← dm]
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp lo
  have right : 2 * ∑ v ∈ R, w v ≤ ∑ v, w v := by
    have eq : (∑ v ∈ R, w v) + (∑ v ∈ W with p v ≤ a, w v) = D := by
      unfold R D
      rw [sum_filter,sum_filter,← sum_add_distrib]
      exact sum_congr rfl fun v _ => by split_ifs <;> grind
    change D/2 ≤ ∑ v ∈ W with p v ≤ a, w v at hi
    linarith
  have eq : (∑ v ∈ L, f v) + (∑ v ∈ R, f v) = ∑ v, f v := by
    rw [← show ∑ v ∈ W, f v = ∑ v, f v from
      sum_subset (subset_univ _) fun v _ no => by simp [f,supp v no]]
    unfold L R
    rw [sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro v _
    rcases lt_trichotomy (p v) a with h|h|h
    · simp [h,h.not_gt]
    · simp [h,f]
    simp [h,h.not_gt]
  have mem (v) (nz : w v ≠ 0) : v ∈ W := by_contra fun no => nz (supp v no)
  have moment :
      (∑ v ∈ W, (if p v < a then f v else 0,if a < p v then f v else 0)) =
        (∑ v ∈ L, f v, ∑ v ∈ R, f v) := by
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,L,R,sum_filter]
  unfold splitMeter
  dsimp only
  rw [moment]
  change ProjectionSplit w p a (if (∑ v ∈ R, f v) ≤ ∑ v ∈ L, f v then L else R) ∧
    (if (∑ v ∈ R, f v) ≤ ∑ v ∈ L, f v then L else R) ⊆ W ∧ _
  split
  next h =>
    refine ⟨⟨left,?_,show ∑ v, f v ≤ 2*∑ v ∈ L, f v by linarith⟩,filter_subset _ _,time⟩
    intro u hu v hv nz
    have lt := (mem_filter.mp hu).2
    have le : a ≤ p v := le_of_not_gt fun e => hv (mem_filter.mpr ⟨mem v nz,e⟩)
    rw [sub_sq_comm (p u),sub_sq_comm (p u)]
    exact pow_le_pow_left₀ (sub_nonneg.mpr lt.le) (by linarith) _
  next h =>
    refine ⟨⟨right,?_,show ∑ v, f v ≤ 2*∑ v ∈ R, f v by linarith⟩,filter_subset _ _,time⟩
    intro u hu v hv nz
    have lt := (mem_filter.mp hu).2
    have le : p v ≤ a := le_of_not_gt fun e => hv (mem_filter.mpr ⟨mem v nz,e⟩)
    exact pow_le_pow_left₀ (sub_nonneg.mpr lt.le) (by linarith) _

omit [DecidableEq V] in
theorem projection_split (hw : ∀ v, 0 ≤ w v) (pos : 0 < ∑ v, w v) (p : V → ℝ) :
    ∃ a L, ProjectionSplit w p a L := by
  classical
  exact ⟨_,_,(splitMeter_spec univ hw (by simp) pos p).1⟩

end GraphAlgorithms.Congestion

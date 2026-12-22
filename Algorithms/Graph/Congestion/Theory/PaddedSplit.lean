import Algorithms.Matrix.Order.Theory.Padding
import Algorithms.Graph.Congestion.Theory.Median

/-! Compare the sides of a split after padding the active set with
zero-weight vertices. Padded keys can lie on either side, so intersect
the resulting mask with the active set. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset MatrixAlgorithms.Order
variable {V : Type} [DecidableEq V] {A W : Finset V} {p q d : V → ℝ}

theorem splitMeter_padding (sub : W ⊆ A)
    (zero : ∀ v ∈ A, v ∉ W → d v = 0) (eq : ∀ v ∈ W, p v = q v)
    (nn : ∀ v ∈ W, 0 ≤ d v) (pos : 0 < ∑ v ∈ W, d v) :
    (splitMeter A d p).1.2 ∩ W = (splitMeter W d q).1.2 := by
  let a := (quantile q d W ((∑ v ∈ W, d v)/2)).1
  have center : (quantile p d A ((∑ v ∈ A, d v)/2)).1 = a := by
    rw [← sum_subset sub zero]
    exact quantile_padding sub zero eq nn (half_pos pos) (by linarith)
  have moment (f : ℝ → Prop) [DecidablePred f] :
      (∑ v ∈ A, if f (p v) then d v * (p v-a)^2 else 0) =
        ∑ v ∈ W, if f (q v) then d v * (q v-a)^2 else 0 := by
    apply sum_padding sub
    · exact fun v h hv => by simp [zero v h hv]
    exact fun v h => by rw [eq v h]
  simp only [splitMeter,Prod.fst_sum,Prod.snd_sum]
  rw [center,moment (· < a),moment (a < ·)]
  ext v
  by_cases hv : v ∈ W
  · simp only [mem_inter,hv,and_true]
    split <;> simp [mem_filter,hv,sub hv,eq v hv,a]
  simp only [mem_inter,hv,and_false]
  split <;> simp [hv]

end GraphAlgorithms.Congestion

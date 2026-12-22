import Algorithms.Matrix.Order.Theory.Weighted

/-! Zero-weight padding leaves a weighted order statistic unchanged.
Keys in the padding are unrestricted, even when they coincide with the cutoff. -/
noncomputable section
namespace MatrixAlgorithms.Order
open Finset
variable {V : Type} {A W : Finset V} {p q d : V → ℝ} {t : ℝ}

theorem sum_padding {f g : V → ℝ} (sub : W ⊆ A) (zero : ∀ v ∈ A, v ∉ W → f v = 0)
    (eq : ∀ v ∈ W, f v = g v) : ∑ v ∈ A, f v = ∑ v ∈ W, g v :=
  (sum_subset sub zero).symm.trans (sum_congr rfl eq)

theorem quantile_padding [DecidableEq V] (sub : W ⊆ A)
    (zero : ∀ v ∈ A, v ∉ W → d v = 0) (eq : ∀ v ∈ W, p v = q v)
    (nn : ∀ v ∈ W, 0 ≤ d v) (pos : 0 < t) (fit : t ≤ ∑ v ∈ W, d v) :
    (quantile p d A t).1 = (quantile q d W t).1 := by
  have nn' (v) (h : v ∈ A) : 0 ≤ d v := by
    by_cases hv : v ∈ W
    · exact nn v hv
    exact (zero v h hv).ge
  have same (f : ℝ → Prop) [DecidablePred f] :
      (∑ v ∈ A with f (p v), d v) = ∑ v ∈ W with f (q v), d v := by
    rw [sum_filter,sum_filter]
    apply sum_padding sub
    · exact fun v h hv => by simp [zero v h hv]
    exact fun v h => by rw [eq v h]
  obtain ⟨lo,hi,_⟩ := quantile_strict p d A t nn' pos (by rwa [← sum_subset sub zero])
  apply quantile_of_crossing q d nn pos fit
  · rw [← same (· < (quantile p d A t).1)]; exact lo
  rw [← same (· ≤ (quantile p d A t).1)]; exact hi

end MatrixAlgorithms.Order

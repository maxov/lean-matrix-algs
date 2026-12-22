import Algorithms.Matrix.Sparse.Theory.Groups
import Algorithms.Matrix.Sparse.Theory.Support
import Algorithms.Matrix.Order.Theory.Weighted

/-! Transport a weighted order statistic to the compact numbering used for sparse matrices. -/
noncomputable section
namespace MatrixAlgorithms.COO
open Finset
variable {V : Type} (A : Finset V)

theorem sum_pack (f : V → ℝ) : ∑ i, pack A f i = ∑ v ∈ A, f v := by
  rw [← sum_attach A f]
  exact Fintype.sum_equiv A.equivFin.symm _ _ (fun _ => rfl)

variable [DecidableEq V]

theorem quantile_transport {I : Type} [Fintype I] [DecidableEq I] (atKey : I → V)
    (mem : ∀ i, atKey i ∈ A) (sum : ∀ f : V → ℝ, ∑ i, f (atKey i) = ∑ v ∈ A, f v)
    (p d : V → ℝ) {t : ℝ}
    (nn : ∀ v ∈ A, 0 ≤ d v) (pos : 0 < t) (fit : t ≤ ∑ v ∈ A, d v) :
    (Order.quantile (p ∘ atKey) (d ∘ atKey) univ t).1 = (Order.quantile p d A t).1 := by
  have positive (i : I) (_ : i ∈ univ) : 0 ≤ (d ∘ atKey) i := nn _ (mem i)
  obtain ⟨small,big,_⟩ := Order.quantile_strict (p ∘ atKey) (d ∘ atKey) univ t positive pos
    (by simpa only [Function.comp_apply,sum] using fit)
  rw [sum_filter] at small big
  apply Order.quantile_of_crossing _ _ nn pos fit
  · rw [sum_filter,← sum]; exact small
  rw [sum_filter,← sum]; exact big

theorem quantile_pack (p d : V → ℝ) {t : ℝ}
    (nn : ∀ v ∈ A, 0 ≤ d v) (pos : 0 < t) (fit : t ≤ ∑ v ∈ A, d v) :
    (Order.quantile (pack A p) (pack A d) univ t).1 = (Order.quantile p d A t).1 :=
  quantile_transport A (fun i => (A.equivFin.symm i).val) (fun _ => Subtype.property _)
    (sum_pack A) p d nn pos fit

variable [Fintype V]

theorem quantile_flatten (p d : V → ℝ) {t : ℝ}
    (nn : ∀ v, 0 ≤ d v) (pos : 0 < t) (fit : t ≤ ∑ v, d v) :
    (Order.quantile (flatten p) (flatten d) univ t).1 = (Order.quantile p d univ t).1 :=
  quantile_transport univ (Fintype.equivFin V).symm (fun _ => mem_univ _)
    sum_flatten p d (fun _ _ => nn _) pos fit

end MatrixAlgorithms.COO

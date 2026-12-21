import AlgorithmMath.UniformCut.Cut.Certificate
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Fin

/-! Conversion between the ordered-field proofs on lists and Mathlib's real sums. -/
namespace UniformCut.CutCertificate

variable {ι : Type}

theorem total_map_sum (xs : List ι) (f : ι → ℝ) : total xs f = (xs.map f).sum := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp [total, ih]

/-- Index by position, including repeated elements. -/
theorem total_get (xs : List ι) (f : ι → ℝ) :
    total xs f = ∑ i : Fin xs.length, f (xs.get i) :=
  (total_map_sum xs f).trans (Fin.sum_univ_fun_getElem xs f).symm

variable [DecidableEq ι]

theorem total_toFinset (xs : List ι) (nd : xs.Nodup) (f : ι → ℝ) :
    total xs f = ∑ i ∈ xs.toFinset, f i := by
  rw [List.sum_toFinset f nd, total_map_sum]

theorem total_fun_toFinset {Ω : Type*} (xs : List ι) (nd : xs.Nodup) (f : ι → Ω → ℝ) :
    (fun ω => total xs (fun i => f i ω)) = ∑ i ∈ xs.toFinset, f i := by
  funext ω
  rw [total_toFinset xs nd, Finset.sum_apply]

theorem total_finRange {n : ℕ} (f : Fin n → ℝ) :
    total (List.finRange n) f = ∑ i, f i := by
  rw [total_map_sum, Fin.sum_univ_def]

theorem mag_eq_abs (z : ℝ) : mag z = |z| := by
  unfold mag
  split
  · exact (abs_of_nonpos ‹_›).symm
  · exact (abs_of_pos (lt_of_not_ge ‹_›)).symm

end UniformCut.CutCertificate

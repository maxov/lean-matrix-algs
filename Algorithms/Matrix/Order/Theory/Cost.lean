import Algorithms.Matrix.Order.Theory.Prefix
import Algorithms.Matrix.Order.Theory.Fractional

/-! Bounds on comparisons and scan lengths even when there is no
feasible threshold, including empty streams. -/
noncomputable section
namespace MatrixAlgorithms.Order
open Finset
variable {I : Type} [DecidableEq I] (A : Finset I) (p d : I → ℝ) (b : ℝ)

theorem orderDepth_le {n w : ℕ} (pos : 0 < w) (fit : n < 2^w) : orderDepth n ≤ w := by
  by_cases z : n = 0
  · simpa [orderDepth,z] using (show 1 ≤ w from pos)
  exact (Nat.log2_lt z).mpr fit

omit [DecidableEq I] in
theorem quantile_cost :
    (quantile p d A b).2 ≤ A.card * (orderDepth A.card + 1) := by
  let cmp := fun i j => decide (p i ≤ p j)
  obtain ⟨eq,le⟩ := sortMeter_spec cmp (orderDepth A.card) A.toList
    (by rw [length_toList]; exact Nat.lt_log2_self.le)
  rw [length_toList] at le
  rw [Nat.mul_succ]
  exact Nat.add_le_add le ((reach_visits p d _ b).trans_eq (by rw [eq]; simp))

omit [DecidableEq I] in
theorem allocate_cost :
    (allocate A p d b).comparisons ≤ A.card * (orderDepth A.card + 1) :=
  quantile_cost A (fun i => -p i) d b

theorem negativePrefix_cost :
    (negativePrefix p d A).2 ≤ A.card * (orderDepth A.card + 1) := by
  let cmp := fun i j => decide (p j ≤ p i)
  obtain ⟨eq,le⟩ := sortMeter_spec cmp (orderDepth A.card) A.toList
    (by rw [length_toList]; exact Nat.lt_log2_self.le)
  rw [length_toList] at le
  rw [Nat.mul_succ]
  exact Nat.add_le_add le ((prefixLength_le p d _ 0).trans_eq (by rw [eq]; simp))

end MatrixAlgorithms.Order

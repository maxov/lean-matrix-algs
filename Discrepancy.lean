import Discrepancy.NearChecks
import Discrepancy.MoveChecks
import Discrepancy.RoundWork
import Discrepancy.HalvingChecks
import Discrepancy.DirectionRun
import Discrepancy.RealifyChecks
import Discrepancy.ScaleChecks
import Discrepancy.TaylorChecks
import Discrepancy.GridChecks
import Discrepancy.CharChecks
import Discrepancy.DetChecks
import Discrepancy.ProjectChecks
import Discrepancy.ColumnChecks
import Discrepancy.DenseRAM
import Discrepancy.Unique
import Discrepancy.Examples

/-! Low-rank matrix discrepancy.

* `signing_operatorNorm` covers arbitrary Hermitian input.
* `Algorithm.Input.round_correct` gives the signing and search counts for
  Gaussian-rational data. `Algorithm.Input.directions_unique` characterizes
  each branch by an ordered scan of the weighted projector.
* `Algorithm.Input.round_calls` combines the signing theorem with verified
  executions for direction selection, coordinate updates, freezing and
  search on supplied operands. See the README for the scope of the bound.
* `Gaussian.Exact.RAM.Dyadic.search_work` and
  `Gaussian.Exact.RAM.Double.inverse_work` start from raw matrix entries.
-/
namespace MatrixDiscrepancy
open scoped Matrix.Norms.L2Operator

/-- The discrepancy theorem, with both norms written as norms of continuous
linear operators on Euclidean space. There are no algorithmic hypotheses. -/
theorem signing_operatorNorm (n d r : ℕ) (hr : 1 ≤ r)
    (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hrk : ∀ i, (A i).rank ≤ r)
    (z : Fin n → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ‖Matrix.toEuclideanLin (∑ i, (s i - z i) • A i) |>.toContinuousLinearMap‖ ≤
        32 * Real.sqrt ((max 2 (Nat.clog 2 (2*r)) : ℕ) : ℝ) *
          Real.sqrt ‖Matrix.toEuclideanLin (∑ i, A i ^ 2) |>.toContinuousLinearMap‖ := by
  exact signing n d r hr A hA hrk z hz

end MatrixDiscrepancy

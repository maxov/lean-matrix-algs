import Discrepancy.BasisWork
import Discrepancy.Charpoly
import Discrepancy.ColumnScan
import Discrepancy.DenseRAM
import Discrepancy.Existence
import Discrepancy.RealifyWork
import Discrepancy.RoundWork
import Discrepancy.ScaleWork
import Discrepancy.Snap
import Discrepancy.TaylorWork
import Discrepancy.TrialTest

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

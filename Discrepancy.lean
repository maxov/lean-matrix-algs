import AlgorithmMath.Discrepancy
import Discrepancy.Algorithm.RoundWork
import Discrepancy.Algorithm.TrialTest
import Discrepancy.Gaussian.DenseRAM
import Discrepancy.Gaussian.Dyadic.Work
import Discrepancy.Gaussian.Inverse.Work
import Discrepancy.Gaussian.Taylor.Work
import Discrepancy.Projector.Basis.Work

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

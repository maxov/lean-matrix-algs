# Applications

| Reduction | Input and guarantee |
|---|---|
| [Uniform sparsest cut](Cut/Uniform/README.md) | Start from weighted edges. The fixed-program theorem includes preparation, randomness, execution through halt and the probability of failure. |
| [Nonuniform sparsest cut](Cut/Nonuniform/README.md) | Supply the two weight tables and confidence. The probabilistic machine includes the SDP, randomness and rounding. |
| [Matrix discrepancy](Discrepancy/README.md) | Follow the signing procedure from its projection and rounding lemmas to the operator-norm guarantee. |
| [Semidefinite relaxations](SDP/README.md) | MaxCut, Lovász theta, Boolean moments and a client with implicit separation. |

Use `lake build Cut`, `lake build SDP` or `lake build Discrepancy`. The independent
[cut mathematics](../Algorithms/Cut/Common/README.md) is available to
both cut applications.

## Continuing from a randomized result

The congestion approximator builds a list of partitions. One good exit
certifies the list for every demand. Choose the interface according to what
the next proof needs.

* To prove a property of the partitions, use
  [approximator_returns](../Algorithms/Graph/FairFlow/ApproximatorRun.lean).
  See [batch routing](../Examples/Congestion.lean) for a property that
  holds for all later queries on one draw.
* To choose a controller or error budget using the returned partitions,
  use [ApproxOutput.withRows](../Algorithms/Graph/FairFlow/OnlineApprox.lean).
  Its last argument lets [Numerical](Cut/Uniform/Reference/Numerical.lean)
  certify the chosen budget for exactly those rows.
* To run another program on the same memory, use
  [throughHierarchy_spec](../Algorithms/Graph/FairFlow/Pipeline.lean).
  [Pack](Cut/Uniform/Reference/Pack.lean) reads the physical rows with
  `ApproxOutput.rows` and pays for the conversion to pricing data.

## From an input graph to a cut

[Hierarchy.build](Cut/Uniform/Reference/Hierarchy.lean) verifies one execution
from the original graph through rounding, sampling, hierarchy construction,
pricing and the first solver request. The original weights and fallback
cut remain available. [Contract.continueWith](Cut/Uniform/Reference/PreparedGame.lean)
replaces the final halt with [one numerical turn](Cut/Uniform/Reference/FirstTurn.lean)
or [the entire game](Cut/Uniform/Reference/Complete.lean). Each continuation
proves its time and failure bound for the board it receives. The setup
failure probability is charged once, including faults and timeouts.

The hierarchy program above is specialized to the measured scale.
[Family](Cut/Uniform/Family/Run.lean) and [Fixed](Cut/Uniform/Fixed/Verified.lean)
use the same verified input setup and select the hierarchy after reading
the scale. Fixed uses one instruction list across all supported sizes.

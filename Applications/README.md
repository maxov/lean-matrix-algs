# Applications

| Reduction | Input and guarantee |
|---|---|
| [Uniform sparsest cut](Cut/Uniform/README.md) | Start from weighted edges. The fixed-program theorem includes preparation, randomness, execution through halt and the probability of failure. |
| [Nonuniform sparsest cut](Cut/Nonuniform/README.md) | Supply capacities, demands and the required relaxation point. The rounding theorem states its assumptions on that point. |
| [Matrix discrepancy](Discrepancy/README.md) | Follow the signing procedure from its projection and rounding lemmas to the operator-norm guarantee. |

Use `lake build Cut` or `lake build Discrepancy`. The independent
[cut mathematics](../Algorithms/Cut/Common/README.md) is available to
both cut applications.

## Continuing from a randomized result

The congestion approximator certifies a list of partition rows for all
demands on a good exit. [ApproxOutput.rows](../Algorithms/Graph/FairFlow/OnlineApprox.lean)
returns the stored cells, length and approximation guarantee for that
same list. [Numerical](Cut/Uniform/Reference/Numerical.lean) derives the
controller's error bound. [Pack](Cut/Uniform/Reference/Pack.lean) pays to
prepare the data used for pricing. The online
[risk bound](../Algorithms/Graph/FairFlow/ApproximatorRun.lean) also counts
faults and timeouts.

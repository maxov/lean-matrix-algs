import Applications.Cut.Nonuniform.Theory
import Applications.Cut.Nonuniform.Score.Graph
import Applications.Cut.Nonuniform.Score.Work
import Applications.Cut.Nonuniform.Supply.Reduction

/-! Nonuniform sparsest cut with finite sign sampling.

* `SC.integrality_gap` bounds the normalized squared-distance SDP gap.
* `SC.graph_integrality_gap` takes capacity and demand edge lists.
* `SC.run` checks for a free cut before rounding a supplied rational matrix.
* `SC.rounding_reduction` proves the guarantee conditional on the solver point.
* `SC.BatchRAM.work` verifies rounding from raw inputs on the rational RAM.
* `SC.Tapes.reduction` includes the component search and fair bit generation.
-/

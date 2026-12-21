import NonuniformCut.CubeCuts
import NonuniformCut.Embedding
import NonuniformCut.EndToEnd
import NonuniformCut.Examples
import NonuniformCut.ScoreExamples
import NonuniformCut.ComponentChecks
import NonuniformCut.ReductionRAM
import NonuniformCut.GridChecks
import NonuniformCut.MeshChecks
import NonuniformCut.WeightChecks
import NonuniformCut.BatchWeights
import NonuniformCut.TrialChecks
import NonuniformCut.ProjectChecks
import NonuniformCut.RadiusChecks
import NonuniformCut.GramChecks
import NonuniformCut.DigitChecks

/-! Nonuniform sparsest cut with finite sign sampling.

* `SC.integrality_gap` bounds the normalized squared-distance SDP gap.
* `SC.graph_integrality_gap` takes capacity and demand edge lists.
* `SC.run` checks for a free cut before rounding a supplied rational matrix.
* `SC.rounding_reduction` proves the guarantee conditional on the solver point.
-/

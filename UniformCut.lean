import UniformCut.Checks
import UniformCut.MeasuredWork
import UniformCut.OwnerChecks
import UniformCut.PowerTrial
import UniformCut.SampleSketch
import UniformCut.DenseSolve
import UniformCut.ExactChecks
import UniformCut.ExactElimination
import UniformCut.Reference
import UniformCut.SampledChecks
import UniformCut.SampledSolve
import UniformCut.CheckedTrial
import UniformCut.CheckedAlgorithm
import UniformCut.TrialChecks
import UniformCut.NearLinearWork
import UniformCut.NearLinearChecks
import UniformCut.PaperSolve
import UniformCut.SparseScatter
import UniformCut.SparseChecks
import UniformCut.SparseSolve
import UniformCut.SweepRAM

/-! Uniform sparsest cut by pricing random walks.

* `UniformCut.RAM.reference` states both approximation guarantees for a
  `GraphAlgorithms.Graph`, against every valid finite set.
* `UniformCut.Work.measured` bounds replay work conditional on routing,
  setup and solve costs. `UniformCut.Work.capped` handles fallible solvers.
* `UniformCut.Game.verified` bounds pricing and branch executions on that
  controller. Its second machine bound adds dense solves for the supplied
  walk plans, starting vectors and probes.
-/

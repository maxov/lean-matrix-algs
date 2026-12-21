import UniformCut.Chain
import UniformCut.ExactElimination
import UniformCut.ListScore
import UniformCut.LocalSearch
import UniformCut.MeasuredWork
import UniformCut.OwnerWork
import UniformCut.PaperSolve
import UniformCut.Reference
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

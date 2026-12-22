import Algorithms.Cut.Uniform.Theory
import Algorithms.Cut.Uniform.Game.MeasuredWork
import Algorithms.Cut.Uniform.LocalSearch.Work
import Algorithms.Cut.Uniform.Reference.Policy
import Algorithms.Cut.Uniform.Score.List
import Algorithms.Cut.Uniform.Solver.Exact
import Algorithms.Cut.Uniform.Solver.PaperSolve
import Algorithms.Cut.Uniform.SparseTests.Owners.Work
import Algorithms.Cut.Uniform.Sweep.Work

/-! Uniform sparsest cut by pricing random walks.

* `UniformCut.RAM.reference` states both approximation guarantees for a
  `GraphAlgorithms.Graph`, against every valid finite set.
* `UniformCut.Work.measured` bounds replay work conditional on routing,
  setup and solve costs. `UniformCut.Work.capped` handles fallible solvers.
* `UniformCut.Game.verified` bounds pricing and branch executions on that
  controller. Its second machine bound adds dense solves for the supplied
  walk plans, starting vectors and probes.
-/

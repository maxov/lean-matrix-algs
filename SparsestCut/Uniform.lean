import AlgorithmMath.UniformCut
import SparsestCut.Uniform.Game.MeasuredWork
import SparsestCut.Uniform.LocalSearch.Work
import SparsestCut.Uniform.Reference.Policy
import SparsestCut.Uniform.Score.List
import SparsestCut.Uniform.Solver.Exact
import SparsestCut.Uniform.Solver.PaperSolve
import SparsestCut.Uniform.SparseTests.Owners.Work
import SparsestCut.Uniform.Sweep.Work

/-! Uniform sparsest cut by pricing random walks.

* `UniformCut.RAM.reference` states both approximation guarantees for a
  `GraphAlgorithms.Graph`, against every valid finite set.
* `UniformCut.Work.measured` bounds replay work conditional on routing,
  setup and solve costs. `UniformCut.Work.capped` handles fallible solvers.
* `UniformCut.Game.verified` bounds pricing and branch executions on that
  controller. Its second machine bound adds dense solves for the supplied
  walk plans, starting vectors and probes.
-/

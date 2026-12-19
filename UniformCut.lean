import UniformCut.Checks
import UniformCut.Complete
import UniformCut.DenseSolve
import UniformCut.Reference
import UniformCut.SparseChecks
import UniformCut.SparseSolve
import UniformCut.SweepRAM

/-! Uniform sparsest cut by pricing random walks.

* `UniformCut.RAM.reference` states both approximation guarantees for a
  `RealRAM.Graph`, against every valid finite set.
* `UniformCut.Work.measured` bounds replay work conditional on routing,
  setup and solve costs. `UniformCut.Work.capped` handles fallible solvers.
* `UniformCut.RAM` contains separate instruction bounds for RAM kernels.
-/

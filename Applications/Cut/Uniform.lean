import Applications.Cut.Uniform.Theory
import Applications.Cut.Uniform.Family.Bounds
import Applications.Cut.Uniform.Fixed.Verified
import Applications.Cut.Uniform.LocalSearch.Work
import Applications.Cut.Uniform.Reference.FirstTurn
import Applications.Cut.Uniform.Rounding.Counters
import Applications.Cut.Uniform.Rounding.Run
import Applications.Cut.Uniform.Rounding.Scales
import Applications.Cut.Uniform.Score.List
import Applications.Cut.Uniform.Solver.Exact
import Applications.Cut.Uniform.Sweep.Work

/-! Uniform sparsest cut by pricing random walks.

* `UniformCut.RAM.Fixed.verified_simple` proves that one fair-bit program works
  for every connected simple graph with positive weights and at least two vertices.
  `UniformCut.RAM.Fixed.verified` allows parallel edges when m ≤ n².
* `UniformCut.RAM.Family.verified_simple` gives the guarantee for simple
  weighted graphs with logarithmic address width and O(log² n) emitted instructions.
  `UniformCut.RAM.Family.verified` also permits parallel edges when m ≤ n².
* `UniformCut.RAM.Family.correct` verifies the dimension-indexed fair-bit
  program from input cells through the halt returning the cut mask.
* `UniformCut.RAM.preprocess_run` verifies threshold selection and both
  capacity arrays from the original graph.
* `UniformCut.RAM.Hierarchy.firstTurn` runs one online program through the
  first complete numerical turn, including both possible branches.
* `UniformCut.RAM.Hierarchy.numerical` applies the mathematical controller's
  approximation guarantee to the partitions stored by the online setup.
* `UniformCut.RAM.numerical` bounds failure for the cut returned by the
  adaptive game using timed solves and fresh finite-bit probe batches.
* `UniformCut.RAM.priced` combines the online hierarchy, a finite-bit
  reference game and measured work at the checked solver deadline.
* `UniformCut.RAM.PricedState.schedule` bounds numerical failures over the
  full turn cap for the ownership layout in `UniformCut.RAM.FromRows`.
* `UniformCut.RAM.RateLoop.call` verifies the adaptive sequence of rate
  solves and both walk branches from one set of mixed prices.
* `UniformCut.RAM.Scales.spec` computes the entropy and sweep scales.
  `UniformCut.RAM.RateLoop.next_occupation` rounds the checked vector in place.
* `UniformCut.RAM.probe_source` verifies the fair-bit source and arithmetic
  decoder through halt, with a shared row-major buffer.
* `UniformCut.RAM.binary_checked` runs a fair-bit shifted solve through halt.
  `UniformCut.RAM.stream_eq` connects its output to the indexed calls.
* `UniformCut.RAM.Adaptive.solves` controls the risk of timed solver calls
  for adaptive streams of legal systems.
* `UniformCut.RAM.reference` states both approximation guarantees for a
  `GraphAlgorithms.Graph`, against every valid finite set.
* `UniformCut.Work.measured` bounds replay work conditional on routing,
  setup and solve costs. `UniformCut.Work.capped` handles fallible solvers.
* `UniformCut.Game.verified` bounds pricing and branch executions on that
  controller. Its second machine bound adds dense solves for the supplied
  walk plans, starting vectors and probes.
-/

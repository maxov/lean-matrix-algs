import AlgorithmMath.Graph
import GraphAlgorithms.Clique.Work
import GraphAlgorithms.Coalesce.Work
import GraphAlgorithms.Cut.ChooseWork
import GraphAlgorithms.Electrical.Power.Work
import GraphAlgorithms.Electrical.Probe.Work
import GraphAlgorithms.Elimination.SamplingWork
import GraphAlgorithms.Energy.Flow
import GraphAlgorithms.Energy.Sum
import GraphAlgorithms.Incidence.Rows.Plain
import GraphAlgorithms.Incidence.Rows.Step
import GraphAlgorithms.Refinement.LocalSolve
import GraphAlgorithms.Clique.Bucket
import GraphAlgorithms.Sampled.Laplacian.Cholesky
import GraphAlgorithms.Sampled.Laplacian.Solve
import GraphAlgorithms.Sampled.Radix.Connected
import GraphAlgorithms.Sampled.Discrete.Public
import GraphAlgorithms.Sampled.Online.Complexity
import GraphAlgorithms.Sampled.Online.Low.Paper
import GraphAlgorithms.Sampled.Solve.Work
import GraphAlgorithms.Schur.Machine.Work
import GraphAlgorithms.Smoothing.Work
import GraphAlgorithms.Solver.Projection
import GraphAlgorithms.Solver.ShiftedLaplacian
import GraphAlgorithms.Sweep.FirstWork
import GraphAlgorithms.Sweep.Work

/-!
# Graph algorithms

Start with `AlgorithmMath.Graph.Core.Basic` for the weighted graph,
`AlgorithmMath.Graph.Energy.Basic` for quadratic forms and `AlgorithmMath.Graph.Cut.Basic` for capacity.
Use `Edges` for sparse operators and `LapMatrix` for dense assembly.
`Schur` gives exact elimination. The sampled construction connects
`Elimination`, `Concentration` and `Incidence` to `Sampled.Certified`.
-/

import LinearSolvers.Factor.Work
import LinearSolvers.Preconditioned.Prepared
import LinearSolvers.Preconditioned.Space
import LinearSolvers.Projected.Work
import LinearSolvers.Dense.Work
import LinearSolvers.Plans.NormalWork

/-!
# Iteration over stored linear operators

Start with `LinearSolvers.Plans.Richardson` for a fixed iteration count.
Use `LinearSolvers.Preconditioned.Prepared` for preconditioned solves or
`LinearSolvers.Projected.Work` for box constraints. For the error estimate
alone use `AlgorithmMath.Matrix.Solver.Convergence`. Open `MatrixAlgorithms`.
-/

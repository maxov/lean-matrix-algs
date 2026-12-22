import AlgorithmMath.Matrix
import MatrixKernels.COO.Bilinear
import MatrixKernels.COO.Compact
import MatrixKernels.COO.MulVec
import MatrixKernels.COO.Transpose
import MatrixKernels.Core.Bisection
import MatrixKernels.Dense.Bilinear
import MatrixKernels.Dense.MulVec
import MatrixKernels.Elimination.BatchSolve
import MatrixKernels.Freivalds.Discrete
import MatrixKernels.Freivalds.Supply
import MatrixKernels.Indexed.WeightedScatter
import MatrixKernels.Operator.Application
import MatrixKernels.Operator.Normal
import MatrixKernels.Operator.Payload
import MatrixKernels.Operator.Scalar
import MatrixKernels.Order.MedianTail
import MatrixKernels.Rational.Dot
import MatrixKernels.Rational.Pair
import MatrixKernels.Rational.Product
import MatrixKernels.RowMajor.Arithmetic
import MatrixKernels.RowMajor.Backfill
import MatrixKernels.RowMajor.SampleTrace
import MatrixKernels.RowMajor.Trace
import MatrixKernels.Vector.Axpy
import MatrixKernels.Vector.Extrema
import MatrixKernels.Vector.Fold
import MatrixKernels.Vector.LowerBound
import MatrixKernels.Vector.Normalize
import MatrixKernels.Vector.Reciprocal
import MatrixKernels.Vector.StoredPair

/-!
# Matrix kernels and linear operators

Use `MatrixKernels.Vector.Reduction` to compile scalar expressions into reductions.
`MatrixKernels.COO.MulVec` and `MatrixKernels.Dense.MulVec` implement products.
Compose stored maps with `MatrixKernels.Operator.Plans`. The iteration layer
lives in `LinearSolvers`. Both libraries use the `MatrixAlgorithms` namespace.
-/

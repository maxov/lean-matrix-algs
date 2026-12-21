import AlgorithmMath.Discrepancy.Algorithm.Motion.Bounds
import AlgorithmMath.Discrepancy.Algorithm.Solve
import AlgorithmMath.Discrepancy.Direction.Unique
import AlgorithmMath.Discrepancy.Gaussian.Charpoly
import AlgorithmMath.Discrepancy.Gaussian.Exact
import AlgorithmMath.Discrepancy.Gaussian.Inverse.Index
import AlgorithmMath.Discrepancy.Gaussian.Scale
import AlgorithmMath.Discrepancy.Gaussian.Taylor.Shift
import AlgorithmMath.Discrepancy.Projector.Basis.Prefix
import AlgorithmMath.Discrepancy.Projector.ColumnScan
import AlgorithmMath.Discrepancy.Signing.Existence

/-!
# Discrepancy mathematics

Hermitian signing and the constructive Gaussian-rational search.
Open `MatrixDiscrepancy`. The search counts candidates and updates.
See `Discrepancy.Algorithm.RoundWork` for calls with RAM costs.
-/

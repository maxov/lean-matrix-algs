import AlgorithmMath.NonuniformCut.Components.Basic
import AlgorithmMath.NonuniformCut.Components.Pass
import AlgorithmMath.NonuniformCut.Elimination.BatchScale
import AlgorithmMath.NonuniformCut.Elimination.Growth
import AlgorithmMath.NonuniformCut.Embedding.CubeCuts
import AlgorithmMath.NonuniformCut.Embedding.Euclidean
import AlgorithmMath.NonuniformCut.Grid.Fold
import AlgorithmMath.NonuniformCut.Mesh.Peak
import AlgorithmMath.NonuniformCut.Reduction.EndToEnd
import AlgorithmMath.NonuniformCut.Relaxation.Graph
import AlgorithmMath.NonuniformCut.Rounding.Sweep
import AlgorithmMath.NonuniformCut.Score.Minimum
import AlgorithmMath.NonuniformCut.Trial.Reindex

/-!
# NonuniformCut mathematics

The relaxation, embedding, free cuts and reduction from a supplied SDP
point. Open `SC`. For costs of the rational programs including fair-bit
generation, see `SparsestCut.Nonuniform.Supply.Reduction`.
-/

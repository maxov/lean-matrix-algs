import AlgorithmMath.UniformCut.Complexity.Capped
import AlgorithmMath.UniformCut.Complexity.Complete
import AlgorithmMath.UniformCut.Examples.Chain
import AlgorithmMath.UniformCut.LocalSearch.Minimum
import AlgorithmMath.UniformCut.Network.Electrical
import AlgorithmMath.UniformCut.Reference.Results
import AlgorithmMath.UniformCut.Sweep.FirstChoice

/-!
# UniformCut mathematics

Cut scores, local optimality, pricing walks and the conditional work
model. `SparsestCut.Uniform.Reference.Policy` connects these results to the graph
representation and the executable cut evaluator.
-/

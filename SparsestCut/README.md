# Sparsest cut

Use `lake build SparsestCut` for both variants. Choose an import by the
denominator of the cut score. The two interfaces have different hypotheses.

## Source map

| Task | Mathematics | Executable programs |
|---|---|---|
| Compare capacity with the smaller side size | [AlgorithmMath.UniformCut](../AlgorithmMath/UniformCut.lean) | [SparsestCut.Uniform](Uniform.lean) · [Pricing walks and solver costs](Uniform/) |
| Compare separated capacity with separated demand | [AlgorithmMath.NonuniformCut](../AlgorithmMath/NonuniformCut.lean) | [SparsestCut.Nonuniform](Nonuniform.lean) · [Rounding a supplied SDP point](Nonuniform/) |

The [uniform guide](Uniform/README.md) distinguishes the approximation
guarantee from the cost of realizing the policy. The
[nonuniform guide](Nonuniform/README.md) describes what the input point
must satisfy and which costs include fair bits. The variants share
[sweep mathematics](../AlgorithmMath/NonuniformCut/Rounding/Sweep.lean).
Ordinary graph capacity and threshold queries are in
[GraphAlgorithms](../GraphAlgorithms/README.md).

```lean
import SparsestCut.Uniform.Reference.Policy
import SparsestCut.Nonuniform.Supply.Reduction

#check UniformCut.RAM.reference
#check SC.Tapes.reduction
```

[Checked clients](../AlgorithmTests/README.md) · [Costs and assumptions](../docs/TOPICS.md#sparsest-cut)

# Sparsest cut

Use `lake build Cut` for both variants. Choose an import by the
denominator of the cut score. The two interfaces have different hypotheses.

## Source map

[Common](Common/) contains the finite sums, sweep and certificate lemmas used by both branches.

| Task | Mathematics | Executable programs |
|---|---|---|
| Compare capacity with the smaller side size | [Algorithms.Cut.Uniform.Theory](Uniform/Theory.lean) | [Algorithms.Cut.Uniform](Uniform.lean) · [Pricing walks and solver costs](Uniform/) |
| Compare separated capacity with separated demand | [Algorithms.Cut.Nonuniform.Theory](Nonuniform/Theory.lean) | [Algorithms.Cut.Nonuniform](Nonuniform.lean) · [Rounding a supplied SDP point](Nonuniform/) |

The [uniform guide](Uniform/README.md) distinguishes the approximation
guarantee from the cost of realizing the policy. The
[nonuniform guide](Nonuniform/README.md) describes what the input point
must satisfy and which costs include fair bits. The variants share
[sweep mathematics](Common/Theory/Sweep.lean).
Ordinary graph capacity and threshold queries are in
[Algorithms.Graph](../Graph/README.md).

```lean
import Algorithms.Cut.Uniform.Reference.Policy
import Algorithms.Cut.Nonuniform.Supply.Reduction

#check UniformCut.RAM.reference
#check SC.Tapes.reduction
```

[Checked clients](../../Tests/README.md) · [Costs and assumptions](../../docs/TOPICS.md#sparsest-cut)

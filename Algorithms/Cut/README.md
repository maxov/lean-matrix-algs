# Sparsest cut

Use `lake build Cut` for both variants. Choose an import by the
denominator of the cut score. The two interfaces have different hypotheses.

## Source map

[Common](Common/) contains the finite sums, sweep and certificate lemmas used by both branches.

| Task | Mathematics | Executable programs |
|---|---|---|
| Compare capacity with the smaller side size | [Algorithms.Cut.Uniform.Theory](Uniform/Theory.lean) | [Algorithms.Cut.Uniform](Uniform.lean) · [Pricing walks and solver costs](Uniform/) |
| Compare separated capacity with separated demand | [Algorithms.Cut.Nonuniform.Theory](Nonuniform/Theory.lean) | [Algorithms.Cut.Nonuniform](Nonuniform.lean) · [Rounding a supplied SDP point](Nonuniform/) |

[RAM.Family.verified_simple](Uniform/Family/Bounds.lean) verifies a fair-bit RAM
program from a simple weighted graph to a cut mask. It uses logarithmic
address width. The compiled program contains O(log² n) instructions. Failure probability is at most
n⁻³, including faults and timeouts. The
[uniform guide](Uniform/README.md) explains the input assumptions,
approximation factors and execution bounds. The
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

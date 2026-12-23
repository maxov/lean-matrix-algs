# Sparsest cut

Use `lake build Cut` for both variants. Choose an import by the
denominator of the cut score. The two interfaces have different hypotheses.

## Source map

[Common](../../Algorithms/Cut/Common/) contains the finite sums, sweep and certificate lemmas used by both branches.

| Task | Mathematics | Executable programs |
|---|---|---|
| Compare capacity with the smaller side size | [Applications.Cut.Uniform.Theory](Uniform/Theory.lean) | [Applications.Cut.Uniform](Uniform.lean) · [Pricing walks and solver costs](Uniform/) |
| Compare separated capacity with separated demand | [Applications.Cut.Nonuniform.Theory](Nonuniform/Theory.lean) | [Applications.Cut.Nonuniform](Nonuniform.lean) · [Rounding a supplied SDP point](Nonuniform/) |

[RAM.Fixed.verified_simple](Uniform/Fixed/Verified.lean) verifies one fair-bit
exact-real RAM program for all connected simple graphs with positive edge
weights and at least two vertices. It returns an O(√log n) approximate cut
in nearly linear time and workspace with logarithmic address width.
Failure probability is at most n⁻³, including faults and timeouts. The
[uniform guide](Uniform/README.md) explains the input assumptions,
approximation factors and execution bounds. The
[nonuniform guide](Nonuniform/README.md) describes what the input point
must satisfy and which costs include fair bits. The variants share
[sweep mathematics](../../Algorithms/Cut/Common/Theory/Sweep.lean).
Ordinary graph capacity and threshold queries are in
[Algorithms.Graph](../../Algorithms/Graph/README.md).

```lean
import Applications.Cut.Uniform.Reference.Policy
import Applications.Cut.Nonuniform.Supply.Reduction

#check UniformCut.RAM.reference
#check SC.Tapes.reduction
```

[Checked clients](../../Tests/README.md) · [Costs and assumptions](../../docs/TOPICS.md#sparsest-cut)

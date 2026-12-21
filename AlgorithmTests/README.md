# Regression clients

`lake build AlgorithmTests` checks the clients together. Use
`lake build AlgorithmTests.Matrix` for a single subject or
`lake env lean AlgorithmTests/Matrix/Product/Sparse.lean` after building
its dependencies to check just one file. Each example imports the
operation it exercises. No production library imports this library.

## Source map

| Suite | Start with |
|---|---|
| [Foundations](Foundations/) | [Sampling contracts](Foundations/Sampling.lean) |
| [Matrix](Matrix/) | [Vector reductions](Matrix/Vector/Reduction.lean), [operators](Matrix/Operator/Composite.lean), [iteration](Matrix/Solver/Iteration.lean), [Freivalds](Matrix/Randomized.lean) |
| [Graph](Graph/) | [Sparse products](Graph/Edges.lean) and [energy](Graph/Energy.lean) |
| [Bits](Bits/) | [Fraction sizes](Bits/Fractions.lean) and [streaming](Bits/Streaming.lean) |
| [Discrepancy](Discrepancy/) | [Signing](Discrepancy/Signing.lean) |
| [UniformCut](UniformCut/) | [Local search](UniformCut/LocalSearch.lean) |
| [NonuniformCut](NonuniformCut/) | [Rounding](NonuniformCut/Rounding.lean) |

Add a client to its subject root, for example [Matrix.lean](Matrix.lean).
Keep reusable lemmas in their defining libraries. The
[contributor guide](../CONTRIBUTING.md#verification) lists the full checks.

# Regression clients

`lake build Tests` checks the clients together. Use
`lake build Tests.Matrix` for a single subject or
`lake env lean Tests/Matrix/Product/Sparse.lean` after building
its dependencies to check just one file. Each example imports the
operation it exercises. No production library imports this library.

## Source map

[Cut](Cut/) · [Laplacian](Laplacian/) · [Solvers](Solvers/)

| Suite | Start with |
|---|---|
| [Foundations](Foundations/) | [Sampling contracts](Foundations/Sampling.lean) |
| [Matrix](Matrix/) | [Vector reductions](Matrix/Vector/Reduction.lean), [operators](Matrix/Operator/Composite.lean), [Freivalds](Matrix/Randomized.lean) |
| [Solvers](Solvers/) | [Iteration](Solvers/Iteration.lean) and [preconditioning](Solvers/Preconditioned.lean) |
| [SDP](SDP/) | [Graph relaxations](SDP/Graph.lean) |
| [Laplacian](Laplacian/) | [Online solver and pivot tests](Laplacian/Online.lean) |
| [Graph](Graph/) | [Sparse products](Graph/Edges.lean) and [energy](Graph/Energy.lean) |
| [Bits](Bits/) | [Fraction sizes](Bits/Fractions.lean) and [streaming](Bits/Streaming.lean) |
| [Applications.Discrepancy](Discrepancy/) | [Signing](Discrepancy/Signing.lean) |
| [Applications.Cut.Uniform](Cut/Uniform/) | [Local search](Cut/Uniform/LocalSearch.lean) |
| [Applications.Cut.Nonuniform](Cut/Nonuniform/) | [Rounding](Cut/Nonuniform/Rounding.lean) |

Add a client to its subject root, for example [Matrix.lean](Matrix.lean).
Keep reusable lemmas in their defining libraries. The
[contributor guide](../CONTRIBUTING.md#verification) lists the full checks.

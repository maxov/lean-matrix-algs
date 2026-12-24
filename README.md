# Verified matrix and graph algorithms

Lean proofs of what algorithms compute, how they run and what they cost on
[CSLib Frontier](https://github.com/cslib-community/cslib-frontier/tree/552d1a36b4bb772c8cdf26274efcee06ea9d190d).

[Reading paths](docs/NAVIGATION.md) · [Theorem index](docs/TOPICS.md) ·
[Dependency map](docs/IMPORTS.md) · [Migration](docs/MIGRATION.md)

## Start with one proof

[Multiply a sparse matrix](Examples/Sparse.lean) with two entries in the
same position. Both contribute to the answer and both count toward the
runtime. Follow the [definition](Algorithms/Matrix/Sparse/MulVec/Theory.lean),
[correctness](Algorithms/Matrix/Sparse/MulVec/Correctness.lean) and
[cost](Algorithms/Matrix/Sparse/MulVec/Complexity.lean).

```lean
import Algorithms.Matrix.Sparse.MulVec

#check Matrix.Sparse.mulVec_correct
#check Matrix.Sparse.mulVec_run
#check Matrix.Sparse.mulVec_work
```

For the [Laplacian solver](Algorithms/Laplacian/README.md), start with
[one call](Examples/Laplacian.lean) and the [paper results](Algorithms/Laplacian/Results/KyngSachdeva.lean).
The uniform solver builds a factor once and reuses it. The low-degree
factorization gives a size bound on every output.

For [general semidefinite programming](Algorithms/Solvers/SDP/README.md),
choose between exact feasibility under quantitative interior bounds
and controlled residuals in a box. The [applications](Applications/SDP/README.md)
derive the bounds for MaxCut, Lovász theta and Boolean moments.

## Library guides

The four directories answer different questions. Keep the theorem about
the mathematical result independent of execution whenever possible.

| Layer | What belongs here | Where to start |
|---|---|---|
| [Foundations](Foundations/README.md) | Shared pure mathematics | [Recursion](Foundations/Recursion/), [finite probability](Foundations/Probability/) and [arithmetic](Foundations/Arithmetic/) |
| [Computation](Computation/README.md) | Local contracts for CSLib Frontier programs | [Representations](Computation/RAM/Realization.lean), [composition](Computation/RAM/Composition.lean) and [storage](Computation/Memory/) |
| [Algorithms](Algorithms/README.md) | Reusable mathematical operations and their verified implementations | [Matrix](Algorithms/Matrix/README.md), [Solvers](Algorithms/Solvers/README.md), [Graph](Algorithms/Graph/README.md) and [Laplacian](Algorithms/Laplacian/README.md) |
| [Applications](Applications/README.md) | End-to-end reductions, inputs and accuracy budgets | [Uniform cut](Applications/Cut/Uniform/README.md), [nonuniform cut](Applications/Cut/Nonuniform/README.md) and [discrepancy](Applications/Discrepancy/README.md) |

Use `lake build Matrix` for a subject and `import Algorithms.Matrix` in Lean.
Use [`import Theory`](docs/THEORY.md) for the machine-independent results.

## Compose verified operations

The [product solver](Examples/Composition.lean) runs Richardson iteration
on a product of two operators. It uses the action and price of each plan
and charges the cost of moving the intermediate result. The proof still
checks when Lean cannot unfold the composition or solver implementation.

[Alternating corrections](Examples/Alternating.lean) takes a second step
on the updated residual. The same solver contract gives a bound through
halt. A separate proof shows how the two contraction factors multiply.

The [batch routing example](Examples/Congestion.lean) uses the rows
returned by one randomized build for any number of demands. The
[UniformCut workflow](Applications/README.md#from-an-input-graph-to-a-cut)
shows how to continue from those rows in the running program.

[Worked examples](Examples/README.md) use focused public imports.
[Tests](Tests/README.md) cover edge cases and regression proofs.
To update an older client, [migrate its imports](docs/MIGRATION.md).
The [architecture record](docs/ARCHITECTURE.md) explains what changed in
the proofs and how to repeat the storage experiment.

## Build and audit

Use the [pinned Lean toolchain](lean-toolchain) or the [Nix shell](shell.nix).
On a fresh checkout, `lake exe cache get` fetches Mathlib's cache.

```sh
lake build
lake env lean Examples/Sparse.lean
lake env lean --run scripts/Catalog.lean --math convergence
lake env lean Audit.lean
```

Run `bash scripts/verify.sh` for the [full checks](CONTRIBUTING.md#verification),
including the documentation, dependency boundaries, axioms and kernel replay.

[Contribute an algorithm](CONTRIBUTING.md) · [Frontier contributions](UPSTREAM.md)

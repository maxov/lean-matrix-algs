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

## Library guides

Use `lake build Matrix` for a chapter and `import Algorithms.Matrix` in Lean.
For just the mathematics use [Algorithms.Theory](docs/THEORY.md).
Each chapter keeps its definitions and proofs beside the programs that use them.

| Chapter | What you can learn |
|---|---|
| 1 · [Foundations](Algorithms/Foundations/README.md) | Recursion, finite probability and arithmetic bounds |
| 2 · [Machine](Algorithms/Machine/README.md) | RAM programs, frames, costs, randomness and tape compilation |
| 3 · [Matrix](Algorithms/Matrix/README.md) | Vector reductions, representations, operators, elimination, [dot products](Algorithms/Matrix/DotProduct/README.md) and Freivalds |
| 4 · [Solvers](Algorithms/Solvers/README.md) | Richardson iteration, preconditioning, sparse factors and projection |
| 5 · [Graph](Algorithms/Graph/README.md) | Incidence, energy, electrical responses, capacities and sweeps |
| 6 · [Laplacian](Algorithms/Laplacian/README.md) | Schur complements, sampled factorization, refinement and [randomized cost](docs/EXACT_RANDOMNESS.md) |
| 7 · [Discrepancy](Algorithms/Discrepancy/README.md) | Signing, Gaussian analysis, projection and rounding |
| 8 · [Cut](Algorithms/Cut/README.md) | [Uniform pricing walks](Algorithms/Cut/Uniform/README.md) and [nonuniform rounding](Algorithms/Cut/Nonuniform/README.md) |

[Worked examples](Examples/README.md) use focused public imports.
[Tests](Tests/README.md) cover edge cases and regression proofs.
[Existing umbrella imports](docs/MIGRATION.md) remain available.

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

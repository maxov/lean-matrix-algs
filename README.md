# Verified matrix and graph algorithms

Lean proofs of mathematical correctness, execution and cost on [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/tree/552d1a36b4bb772c8cdf26274efcee06ea9d190d). Start with the [topic index](docs/TOPICS.md) for focused imports, assumptions and runnable examples across all seven libraries.

* **Find a theorem.** [Richardson convergence](MatrixAlgorithms/Convergence.lean) and [Hermitian signing](Discrepancy/Existence.lean) need no machine model. See the [pure imports and namespaces](docs/DEPENDENCIES.md).
* **Combine algorithms.** Try a [sparse product](MatrixAlgorithms/Tests/Sparse.lean), [composite operator](MatrixAlgorithms/Tests/Composite.lean), [iterative solver](MatrixAlgorithms/Tests/Iteration.lean) or [randomized verifier](MatrixAlgorithms/Tests/Randomized.lean).
* **Follow a proof.** Trace a [live call](MatrixAlgorithms/Tests/LiveProduct.lean) from [setup and execution](MatrixAlgorithms/COO/MulVec.lean) to the [sparse kernel](MatrixAlgorithms/SparseProduct.lean). The [contributor guide](CONTRIBUTING.md) walks through adding an algorithm.

## First reduction

Save this as `Distance.lean` and run `lake env lean Distance.lean` after building.

```lean
import MatrixAlgorithms.Vector.Reduction

open MatrixAlgorithms Cslib.GenericRAM.Algebraic

example : RealComputableInO Vector.squaredDistance (· + 1) Vector.PairInput.n :=
  Vector.differenceSquared.sum_work
```

The reduction sums (xᵢ − yᵢ)² and takes at most 10n + 11 instructions including halt. [Compile your own summand](MatrixAlgorithms/Tests/Reduction.lean) or [specialize the pure convergence theorem](MatrixAlgorithms/Tests/Convergence.lean).

## Build and audit

Use the [pinned Lean toolchain](lean-toolchain). An optional [Nix shell](shell.nix) is available. On a fresh checkout, `lake exe cache get` fetches Mathlib's cache.

```sh
lake build
lake env lean MatrixAlgorithms/Tests/Sparse.lean
lake env lean Audit.lean
```

The build includes the separate test roots and the linked Lean examples. Run [all checks](CONTRIBUTING.md#verification), including guide snippets and kernel replay, with `bash scripts/verify.sh`.

See the [migration guide](docs/MIGRATION.md), [navigation audit](docs/NAVIGATION.md) and [upstream notes](UPSTREAM.md).

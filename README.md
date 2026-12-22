# Verified matrix and graph algorithms

Lean proofs of mathematical correctness, execution and cost on [CSLib Frontier](https://github.com/cslib-community/cslib-frontier/tree/552d1a36b4bb772c8cdf26274efcee06ea9d190d). Start with the [topic index](docs/TOPICS.md) for focused imports, assumptions and runnable examples across the project.

* **Find a theorem.** [Richardson convergence](AlgorithmMath/Matrix/Solver/Convergence.lean) and [Hermitian signing](AlgorithmMath/Discrepancy/Signing/Existence.lean) need no machine model. See the [pure imports and namespaces](docs/DEPENDENCIES.md).
* **Combine algorithms.** Try a [sparse product](AlgorithmTests/Matrix/Product/Sparse.lean), [composite operator](AlgorithmTests/Matrix/Operator/Composite.lean), [iterative solver](AlgorithmTests/Matrix/Solver/Iteration.lean) or [randomized verifier](AlgorithmTests/Matrix/Randomized.lean).
* **Use adaptive randomness.** [Exact randomized RAM](docs/EXACT_RANDOMNESS.md) covers uniform and weighted draws from independent words or fair bits, through [trace estimation](MatrixKernels/RowMajor/SampleTrace.lean) and the [Kyng–Sachdeva theorems](GraphAlgorithms/Sampled/Online/Paper.lean).
* **Follow a proof.** Trace a [live call](AlgorithmTests/Matrix/Product/LiveProduct.lean) from [setup and execution](MatrixKernels/COO/MulVec.lean) to the [sparse kernel](MatrixKernels/COO/Kernel.lean). The [contributor guide](CONTRIBUTING.md) walks through adding an algorithm.

## First reduction

Save this as `Distance.lean` and run `lake env lean Distance.lean` after building.

```lean
import MatrixKernels.Vector.Reduction

open MatrixAlgorithms Cslib.GenericRAM.Algebraic

example : RealComputableInO Vector.squaredDistance (· + 1) Vector.PairInput.n :=
  Vector.differenceSquared.sum_work
```

The reduction sums (xᵢ − yᵢ)² and takes at most 10n + 11 instructions including halt. [Compile your own summand](AlgorithmTests/Matrix/Vector/Reduction.lean) or [specialize the pure convergence theorem](AlgorithmTests/Matrix/Solver/Convergence.lean).

## Library guides

Each row is a Lake target. Use `lake build MatrixKernels` for a whole library or `lake build MatrixKernels.COO.MulVec` for a single operation and its dependencies.

| Library | Use it for |
|---|---|
| [AlgorithmMath](AlgorithmMath/README.md#source-map) | Machine-independent results, including [linear algebra](AlgorithmMath/Matrix.lean) and [graph theory](AlgorithmMath/Graph.lean) |
| [RAMLib](RAMLib/README.md#source-map) | Programs, effects, loop rules, arithmetic and randomness |
| [MatrixKernels](MatrixKernels/README.md#source-map) | Vector, dense and sparse kernels, elimination, operators and Freivalds |
| [LinearSolvers](LinearSolvers/README.md#source-map) | Iteration, preconditioning, supplied factors and projection |
| [GraphAlgorithms](GraphAlgorithms/README.md#source-map) | Graph operators, cuts, elimination and the [Kyng–Sachdeva Laplacian solver](docs/KYNG_SACHDEVA.md) |
| [BitComplexity](BitComplexity/README.md#source-map) | Tape programs and bit costs |
| [Discrepancy](Discrepancy/README.md#source-map) | Certified signing algorithms |
| [SparsestCut](SparsestCut/README.md#source-map) | [Uniform pricing walks](SparsestCut/Uniform/README.md) and [nonuniform rounding](SparsestCut/Nonuniform/README.md) |
| [AlgorithmTests](AlgorithmTests/README.md#source-map) | Regression proofs and small clients for all subjects |

The seven original umbrella imports still work. For focused imports, [look up or migrate existing code](docs/MIGRATION.md#update-an-existing-project).

## Build and audit

Use the [pinned Lean toolchain](lean-toolchain). An optional [Nix shell](shell.nix) is available. On a fresh checkout, `lake exe cache get` fetches Mathlib's cache.

```sh
lake build
lake env lean AlgorithmTests/Matrix/Product/Sparse.lean
lake env lean Audit.lean
```

The default build includes `AlgorithmTests`. Run [all checks](CONTRIBUTING.md#verification), including guide snippets and kernel replay, with `bash scripts/verify.sh`.

See the [migration guide](docs/MIGRATION.md), [navigation audit](docs/NAVIGATION.md) and [upstream notes](UPSTREAM.md).

# Moving to subject imports

The module paths changed. Existing theorem and definition names remain
available in their original namespaces. For instance, `COO.mulVec_run`
still lives in `MatrixAlgorithms`. The [topic index](TOPICS.md) gives the
smallest tested imports. The default build includes the old umbrella files
in the [Compatibility target](../lakefile.toml).

| Existing umbrella | New imports to consider |
|---|---|
| `AlgorithmMath` | `Algorithms.Theory` or [a single subject's mathematics](THEORY.md) |
| `RAMLib` | `Algorithms.Foundations`, `Algorithms.Machine` |
| `MatrixKernels`, `MatrixAlgorithms` | `Algorithms.Matrix`, `Algorithms.Solvers` |
| `LinearSolvers` | `Algorithms.Solvers` |
| `GraphAlgorithms` | `Algorithms.Graph`, `Algorithms.Laplacian` |
| `BitComplexity` | `Algorithms.Matrix.DotProduct`, `Algorithms.Foundations.Arithmetic.Fraction`, `Algorithms.Machine` |
| `Discrepancy` | `Algorithms.Discrepancy` |
| `SparsestCut`, `UniformCut`, `NonuniformCut` | `Algorithms.Cut`, `Algorithms.Cut.Uniform`, `Algorithms.Cut.Nonuniform` |
| `AlgorithmTests` | `Tests` |

Use the [chapter name](../README.md#library-guides) for a Lake target.
For example, `lake build Solvers` checks the linear solvers. The target
`Theory` checks all machine-independent work.

## Update an existing project

Preview the [migration table](imports.tsv) one import at a time or inspect a
diff for your Lean files. The final command applies the changes.

```sh
python3 scripts/migrate_imports.py --lookup MatrixKernels.COO.MulVec
python3 scripts/migrate_imports.py --lookup GraphAlgorithms.Sampled.Online.Paper
python3 scripts/migrate_imports.py ../MyProject/MyLibrary
python3 scripts/migrate_imports.py --write ../MyProject/MyLibrary
```

The [script](../scripts/migrate_imports.py) handles one import per line,
including `public import` and `import all`. It skips hidden directories,
symlinks and commented imports. It leaves namespace declarations alone.
Build the client after migration. Add focused imports for any incidental
dependencies it used. In particular the low-degree factor no longer imports
the uniform builder, and the matrix theory root no longer includes convergence.

## Laplacian clients

Use `Algorithms.Laplacian.Results.KyngSachdeva` for all paper statements
and the [descriptive aliases](../Algorithms/Laplacian/README.md#choose-a-guarantee).
For a narrow dependency choose `Results.Factorization`, `Results.Solver`,
`Results.Iteration`, `Results.Complexity` or `Results.LowDegree` under
`Algorithms.Laplacian`. The previous online paper module became two imports.
The solver still uses uniform pivots.

## History

[Previous import migration](history/previous-MIGRATION.md) ·
[Frontier migration](history/MIGRATION.md) · [Progress](history/PROGRESS.md) ·
[Comparison](history/COMPARISON.md) · [Sparse solver notes](history/SPARSE_SOLVER.md)

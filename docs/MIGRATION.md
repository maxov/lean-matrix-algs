# Moving to the four layers

| Previous prefix | Current home |
|---|---|
| `Algorithms.Foundations` | `Foundations` |
| `Algorithms.Machine` | `Computation` for generic contracts. See the exceptions below. |
| `Algorithms.Machine.Randomness`, `.Compilation`, `.Turing` | `Computation.Random`, `Computation.Bits.Compilation`, `Computation.Bits.Turing` |
| `Algorithms.Machine.Algebraic.Journal` and `.Exchange` | `Computation.Storage.Journal` and `Computation.Storage.Exchange` |
| Sequence, Traversal and ColumnScatter | `Algorithms.Structures` |
| Select, Gather, Interleave, Broadcast, Project and WordScatter | `Algorithms.Streams` |
| Approximation and Denominator | `Algorithms.Numerics` |
| `Algorithms.Discrepancy`, `Algorithms.Cut` | `Applications.Discrepancy`, `Applications.Cut`. Shared cut facts remain under `Algorithms.Cut.Common`. |
| `Algorithms.Theory` | `Theory` |

The old Machine and Record imports covered several layers. The migration
tool expands each into the required imports. Prefer the focused module
when only one operation is needed. Use `lake build Computation` for the
generic library and `lake build Streams Structures Numerics` for the
reusable algorithms moved out of Machine. Matrix memory clients that use
replay should import `Computation.Memory.Footprint` explicitly.

The regional solver now states its flow results using
[`Regional.FlowAt`](../Algorithms/Graph/FairFlow/RegionalRun.lean).
Its definition is the previous slice in live-edge order. Use
`flow.keep` to carry the result across a write below the solver segment.
The execution and pricing hypotheses are unchanged.

## Earlier umbrella imports

Use the [migration script](../scripts/migrate_imports.py) below to rewrite
the twelve retired imports. It expands each umbrella to its previous direct
imports and preserves `public import`. The tutorial check compiles the
migrated clients. Namespace names remain unchanged. A proof that used the
matrix helper `Elimination.keeps run i test` can use
`RAMLib.Frame.saved run.within i test` from `Computation.Memory.Scratch`.

| Retired umbrella | New imports to consider |
|---|---|
| `AlgorithmMath` | `Theory` or [a single subject's mathematics](THEORY.md) |
| `RAMLib` | `Foundations`, `Computation`, `Algorithms.Numerics.Denominator.Work` |
| `MatrixKernels`, `MatrixAlgorithms` | `Algorithms.Matrix`, `Algorithms.Solvers` |
| `LinearSolvers` | `Algorithms.Solvers` |
| `GraphAlgorithms` | `Algorithms.Graph`, `Algorithms.Laplacian` |
| `BitComplexity` | `Algorithms.Matrix.DotProduct`, `Foundations.Arithmetic.Fraction`, `Computation` |
| `Discrepancy` | `Applications.Discrepancy` |
| `SparsestCut`, `UniformCut`, `NonuniformCut` | `Applications.Cut`, `Applications.Cut.Uniform`, `Applications.Cut.Nonuniform` |
| `AlgorithmTests` | `Tests` |

Use the [library list](../lakefile.toml) to find Lake targets.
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

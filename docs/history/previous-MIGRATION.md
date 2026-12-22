> Historical snapshot of the [previous tree](https://github.com/maxov/lean-matrix-algs/tree/4409e45e2195b0afd468d183dabf687f663388e4). See the current [reading guide](../NAVIGATION.md).

# Migrating to the new libraries

All seven original umbrella imports still work. The library split preserves
declaration names and namespaces from [53ab6a0](https://github.com/maxov/lean-matrix-algs/commit/53ab6a067a8e9fda5fa6ac44d8a3bfc515684b11).
Use the new targets in build and replay commands.

| Previous subject | Production target | Mathematical import | Test import |
|---|---|---|---|
| RAMLib | `RAMLib` | `AlgorithmMath.Foundations` | `AlgorithmTests.Foundations` |
| MatrixAlgorithms | `MatrixKernels` and `LinearSolvers` | `AlgorithmMath.Matrix` | `AlgorithmTests.Matrix` |
| GraphAlgorithms | `GraphAlgorithms` | `AlgorithmMath.Graph` | `AlgorithmTests.Graph` |
| BitComplexity | `BitComplexity` | `AlgorithmMath.Bits` | `AlgorithmTests.Bits` |
| Discrepancy | `Discrepancy` | `AlgorithmMath.Discrepancy` | `AlgorithmTests.Discrepancy` |
| UniformCut | `SparsestCut` via `SparsestCut.Uniform` | `AlgorithmMath.UniformCut` | `AlgorithmTests.UniformCut` |
| NonuniformCut | `SparsestCut` via `SparsestCut.Nonuniform` | `AlgorithmMath.NonuniformCut` | `AlgorithmTests.NonuniformCut` |

[MatrixAlgorithms](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixAlgorithms.lean) imports both matrix libraries.
[UniformCut](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/UniformCut.lean) and [NonuniformCut](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/NonuniformCut.lean)
import the corresponding branch. The three files are compatibility roots.
For a single operation use the [topic index](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/TOPICS.md).

**Focused imports and test imports have moved.** The [map](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/imports.tsv)
covers 1,029 retired paths from the flat layout and 687 from the intermediate directory layout. The 1,680 distinct entries include
`Library.Math` and `Library.Tests`. Each old module maps directly to
one or more current imports. For example, `MatrixAlgorithms.OperatorCost`
exposed both plan prices and diagonal preconditioning. Clients using
only plans can import `MatrixKernels.Operator.Plans`.

## Update an existing project

From this repository, look up a name, preview changes to a client and
then apply them with `--write`.

```sh
python3 scripts/migrate_imports.py --lookup Discrepancy.Existence
python3 scripts/migrate_imports.py ../MyProject/MyLibrary
python3 scripts/migrate_imports.py --write ../MyProject/MyLibrary
```

The [script](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/scripts/migrate_imports.py) accepts Lean files or directories.
It handles one import per line, including `public import` and `import all`.
It scans file headers, skips hidden directories and symbolic links, and
leaves declarations and namespaces alone. Review the diff and rebuild the
client. Change any module names in Lake targets, command lines and prose
separately. A missing entry in the table means the path stayed the same
or was outside the baseline. The script does not rename declarations.

## Common moves

| Previous import | Current import |
|---|---|
| `RAMLib.Algebraic.SamplerLaw` | [RAMLib.Sampling.Law](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/Sampling/Law.lean) |
| `MatrixAlgorithms.Convergence` | [AlgorithmMath.Matrix.Solver.Convergence](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Matrix/Solver/Convergence.lean) |
| `MatrixAlgorithms.SparseProduct` | [MatrixKernels.COO.Kernel](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/COO/Kernel.lean) |
| `MatrixAlgorithms.FreivaldsLaw` | [MatrixKernels.Freivalds.Law](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Freivalds/Law.lean) |
| `GraphAlgorithms.Energy` | [GraphAlgorithms.Energy.Work](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Energy/Work.lean) |
| `GraphAlgorithms.SampleCertified` | [GraphAlgorithms.Sampled.Certified](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Certified.lean) |
| `BitComplexity.TapeDot` | [BitComplexity.Streaming.TapeDot](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/BitComplexity/Streaming/TapeDot.lean) |
| `Discrepancy.Existence` | [AlgorithmMath.Discrepancy.Signing.Existence](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Discrepancy/Signing/Existence.lean) |
| `UniformCut.Reference` | [SparsestCut.Uniform.Reference.Policy](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Reference/Policy.lean) |
| `NonuniformCut.EndToEnd` | [AlgorithmMath.NonuniformCut.Reduction.EndToEnd](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/NonuniformCut/Reduction/EndToEnd.lean) |

## Earlier matrix imports

For clients of [e4a1dbf](https://github.com/maxov/lean-matrix-algs/commit/e4a1dbfc8abebf6fc17ac4629fa5d5ef7ae9c366),
prefix the old imports with `MatrixAlgorithms.`. The recommended imports are complete.

| Old import | Recommended import | Use |
|---|---|---|
| `PairSums` | `AlgorithmMath.Matrix.Vector.Basic` | Pure functions and laws |
| `PairReduction`, `Reductions` | `MatrixKernels.Vector.Reduction` | Compiled expressions and standard examples |
| `Sparse` | `AlgorithmMath.Matrix.COO.Basic` | Coordinate matrices, input and row formula |
| `SparseWork`, `DenseWork` | `MatrixKernels.COO.MulVec`, `MatrixKernels.Dense.MulVec` | Live calls, initialized programs and costs |
| `OperatorAlgebra`, `OperatorCost` | `MatrixKernels.Operator.Plans` | Constructors, action and price rules, and queries |
| `PlanSolver` | `LinearSolvers.Plans.Richardson` | Iteration on plans |
| `VectorWork`, `VectorCompose` | `MatrixKernels.Vector.Arithmetic`, `MatrixKernels.Vector.Composition` | Direct programs and buffer reuse |
| `Flat`, `RowMajor` | `AlgorithmMath.Matrix.RowMajor.Basic`, `MatrixKernels.RowMajor.Layout` | Pure indexing and the contiguous storage layout |
| `NormalWork` | `LinearSolvers.Plans.NormalWork` | Use `MatrixKernels.Operator.Normal` for the general construction |

See also the historical [Frontier ledger](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MIGRATION.md) and
[comparison](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/COMPARISON.md).

## Declaration names

The old matrix-vector theorems are dated deprecated aliases. The new names
retain the original argument order and types. In particular, the two sparse
asymptotic results have different size measures.

| Previous name under `MatrixAlgorithms` | Replacement |
|---|---|
| `Dense.mv_time`, `Dense.mv_run`, `Dense.mv_work` | `Dense.mulVec_time`, `Dense.mulVec_run`, `Dense.mulVec_work` |
| `COO.mv_time`, `COO.mv_run` | `COO.mulVec_time`, `COO.mulVec_run` |
| `COO.mv_sparse` | `COO.mulVec_work` for O(m+z+1) with separate width |
| `COO.mv_work` | `COO.mulVec_work_extent` for the bound charging the input extent |

`Dense.mulVec` and `COO.mulVec` are definitionally equal to the respective
`result` functions. Both have a new `mulVec_call` taking an encoded prefix
and returning a frame. Use `COO.mulVec_exact` for the exact count through
halt on a live input. `COO.width z` is still a cell offset. Use the
logarithmic width on `COO.extent` to invoke `mulVec_run`.

The following spellings coexist without a deprecation warning.

| Original | Discoverable from the operation |
|---|---|
| `Operator.Plan.query`, `Operator.Plan.work` | `query_call`, `query_work` in the same namespace. `query_run` now gives a direct halted execution. |
| `Solver.call`, `Solver.run`, `Solver.uniform` | `solve_call`, `solve_run`, `solve_uniform` |
| `Freivalds.measured`, `Freivalds.executes`, `Freivalds.work` | `verify_call`, `verify_run`, `verify_work` |
| `GraphAlgorithms.energyAt_spec`, `GraphAlgorithms.energy_time` | `GraphAlgorithms.energy_call`, `GraphAlgorithms.energy_run` |

`Chain.of a b` takes data in the order of `A.comp B`. The existing
constructor `⟨k,b,a⟩` retains the execution order. To construct shifted or diagonally preconditioned
inputs, use `Operator.shiftInput` or `Solver.diagonalProblem`. Existing namespaces
`MatrixDiscrepancy` and `SC` and the original umbrella imports are unchanged.

## Focused imports and tests

* Import `AlgorithmMath.Discrepancy.Signing.Existence` for `MatrixDiscrepancy.signing_operatorNorm`.
  The theorem remains available through `Discrepancy`.
* Import `AlgorithmMath.Graph.Energy.Basic` for `EnergyInput`, `energy` and
  the cut-to-indicator conversion. `GraphAlgorithms.Energy.Work` includes the
  scan and execution theorem.
* `MatrixKernels.Vector.LowerBound` exports `Vector.dot_not_free` and
  `Vector.add_not_free` from `VectorChecks`. The dense solver law
  `Richardson.zero_steps` moved from `RichardsonChecks` to `LinearSolvers.Dense.Work`.
* The projection solver is in `GraphAlgorithms.Solver.Projection` as
  `GraphAlgorithms.Solver.projection`. The old `Solver.Checks.projection`
  forwarding definition is deprecated. The `Preconditioned` short schedules are available
  from `LinearSolvers.Preconditioned.Loop`. The negation example has
  public names under `RAMLib.Algebraic.Negation`.
* The 15 example declarations removed from the public roots at 53ab6a0
  are in `AlgorithmTests.Discrepancy.Rational`, `AlgorithmTests.NonuniformCut.Examples` and
  `AlgorithmTests.NonuniformCut.Score`. For the short `SC.Examples` path use
  `AlgorithmTests.NonuniformCut.Rounding`. [Alias checks](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Aliases.lean)
  exercise the older matrix spellings.
* Import each operation you use directly. The graph shifted solver shares
  `MatrixKernels.Operator.Normal` with the COO solver. It no longer
  imports `LinearSolvers.Plans.NormalWork`. For a single query use
  `MatrixKernels.Operator.Application`.

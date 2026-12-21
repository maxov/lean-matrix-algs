# Migrating from the composable algorithms release

The baseline is [e4a1dbf](https://github.com/maxov/lean-matrix-algs/commit/e4a1dbfc8abebf6fc17ac4629fa5d5ef7ae9c366).
All previous module paths still compile. Most moves preserve the entire
declaration name. The old [Frontier migration ledger](../MIGRATION.md) and
[comparison](../COMPARISON.md) refer to the earlier machine migration.

## Matrix imports

Prefix both columns with `MatrixAlgorithms.`. The first nine old modules
in this table are forwarding imports. New code should use the right column.

| Old import | Preferred import | Use |
|---|---|---|
| `PairSums` | `Vector.Basic` | Pure pair, scale, dot and reduction definitions |
| `PairReduction`, `Reductions` | `Vector.Reduction` | Compiled expressions and standard examples together |
| `Sparse` | `COO.Basic` | Coordinate matrices, table, input, result and row formula |
| `SparseWork` | `COO.MulVec` | Live, initialized, through-halt and asymptotic guarantees |
| `DenseWork` | `Dense.MulVec` | The same stages with length-prefixed rows |
| `OperatorAlgebra`, `OperatorCost` | `Operator.Plans` | Constructors, action and cost rules, and standalone queries |
| `PlanSolver` | `Solver.Richardson` | Plans with a compositional iterative solver |
| `VectorInput`, `VectorWork`, `Pointwise`, `VectorCompose`, `Normalize`, `Reciprocal` | `Vector.Basic` for functions | Keep the original imports for the respective programs |
| `DenseInput` | `Dense.Basic` for inputs and results | Keep `DenseInput` for encodings |
| `SparseInput` | `COO.Basic` for `Table` and `Input` | Keep `SparseInput` for encodings |
| `SparseProduct` | `COO.MulVec` for complete execution | Keep `SparseProduct` for the live scatter kernel |
| `DenseWork`, `SparseWork` for address calculations | `Dense.Layout`, `COO.Layout` | Locate data without setting up or executing the product |
| `RowMajor`, `Inverse`, `SolveWork`, `BatchSolve`, `Gram` | `Flat`, `Elimination.Basic`, `Rank` for mathematics | Keep the old program imports for machine results |
| `Middle` | `Median` for the upper median and tie law | Keep `Middle` for the kernel |
| `OperatorInput`, `Preconditioners` for leaves | `Operator.Family` | Storage and standard implementations without a solver |
| `NormalWork` for `Operator.weightedNormal` | `Operator.Normal` | Shared plan construction. Keep `NormalWork` for the sparse instance |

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
`MatrixDiscrepancy` and `SC` and all seven library root names are unchanged.

## Focused imports and tests

* Import `Discrepancy.Existence` for `MatrixDiscrepancy.signing_operatorNorm`.
  The theorem remains available through `Discrepancy`.
* Import `GraphAlgorithms.Energy.Basic` for `EnergyInput`, `energy` and
  the cut-to-indicator conversion. `GraphAlgorithms.Energy` includes the
  scan and execution theorem.
* `MatrixAlgorithms.Vector.LowerBound` exports `Vector.dot_not_free` and
  `Vector.add_not_free` from `VectorChecks`. The dense solver law
  `Richardson.zero_steps` moved from `RichardsonChecks` to `RichardsonWork`.
* The projection solver is in `GraphAlgorithms.Solver.Projection` as
  `GraphAlgorithms.Solver.projection`. The old `Solver.Checks.projection`
  forwarding definition is deprecated. The `Preconditioned` short schedules are available
  from `MatrixAlgorithms.PreconditionedLoop`. The negation example has
  public names under `RAMLib.Algebraic.Negation`.
* The library roots no longer load the 15 fixture declarations from
  `Discrepancy.Examples`, `NonuniformCut.Examples` and
  `NonuniformCut.ScoreExamples`. Import the relevant original example file
  or the library's `.Tests` root. For the small `SC.Examples` path alone,
  `NonuniformCut.Tests.Rounding` suffices. Each historical check file still
  works. [Compatibility tests](../MatrixAlgorithms/Tests/Compatibility.lean)
  exercise the forwarding imports.
* When relying on transitive imports, add an explicit import for each
  operation. For example, the graph shifted solver no longer brings in
  `MatrixAlgorithms.NormalWork`, and plan algebra no longer requires a
  preconditioned loop. For a single query the `Operator.Application` data
  type comes from `MatrixAlgorithms.Application`.

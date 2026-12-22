> Historical snapshot of the [previous tree](https://github.com/maxov/lean-matrix-algs/tree/4409e45e2195b0afd468d183dabf687f663388e4). See the current [reading guide](../NAVIGATION.md).

# Navigation audit

## Library boundaries

At [53ab6a0](https://github.com/maxov/lean-matrix-algs/commit/53ab6a067a8e9fda5fa6ac44d8a3bfc515684b11)
seven subject libraries each built a public root and a regression root.
Grouping files by topic made local proofs easier to find, but a solver
author still had to build all matrix code and tests to build the subject.
The [nine Lake targets](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/lakefile.toml) now separate machine-independent
results, reusable implementations, applications and regression clients.

| Target | Owned modules | Local modules reached by the main import | Modules in kernel replay |
|---|---:|---:|---:|
| AlgorithmMath | 314 | 314 | 314 |
| RAMLib | 49 | 53 | 53 |
| MatrixKernels | 101 | 146 | 146 |
| LinearSolvers | 26 | 90 | 173 |
| GraphAlgorithms | 141 | 311 | 311 |
| BitComplexity | 47 | 82 | 82 |
| Discrepancy | 134 | 275 | 275 |
| SparsestCut | 152 | 579 | 581 |
| AlgorithmTests | 103 | 980 | 980 |

Owned modules include each main root and its directory. The reach count
includes that root and all local dependencies, so rows overlap. Replay
also includes the [three compatibility roots](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/MIGRATION.md).
`MatrixAlgorithms` re-exports both matrix libraries. Each cut root
re-exports just its branch. `SparsestCut.Uniform` reaches 405 modules
and `SparsestCut.Nonuniform` reaches 224. No production module imports a
regression client. See the [direct dependencies](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/DEPENDENCIES.md).

## Trying the current guide

| Task | Checked client | Focused import | Local modules |
|---|---|---|---:|
| Compile a vector reduction | [Squared distance and a new summand](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Vector/Reduction.lean) | `MatrixKernels.Vector.Reduction` | 26 |
| Multiply a sparse matrix | [Execution bound and asymptotic cost](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Product/Sparse.lean) | `MatrixKernels.COO.MulVec` | 31 |
| Compose operators | [Dense after sparse](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Operator/Composite.lean) | `MatrixKernels.Operator.Plans` | 52 |
| Run an iterative solver | [Shifted operator and diagonal correction](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Solver/Iteration.lean) | `LinearSolvers.Plans.Richardson` | 61 |
| State a randomized guarantee | [Soundness and expected cost](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Randomized.lean) | `MatrixKernels.Freivalds.Law` | 52 |
| Prove convergence | [Contraction for diagonal data](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Solver/Convergence.lean) | `AlgorithmMath.Matrix.Solver.Convergence` | 2 |

The [sparse proof walkthrough](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/CONTRIBUTING.md#trace-a-sparse-runtime-result)
connects the formula to the assembled program. The bit split exposed
another dependency. The signed dot-product identity used to require the
seven-stack controller. [Its proof](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Bits/Streaming/Dot.lean)
now reaches four mathematical modules. The [machine proof](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/BitComplexity/Streaming/Dot.lean)
imports that identity.

### Checking the migration

The [import table](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/imports.tsv) covers all moved paths from the flat and
intermediate layouts. I tried the [migration script](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/MIGRATION.md#update-an-existing-project)
on 23 clients from the committed layout and 15 from the intermediate
layout. All compiled independently and a second migration made no changes.
The guide checker also tests every row and compiles isolated examples
against the topic imports and each production or compatibility root.

Moving types between libraries initially changed fourteen generated instance
names. Giving the instances explicit names restored the previous API.
The [catalogs](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/scripts/Catalog.lean) from `--tsv` and `--tsv --tests`
match the 13,991 public names and 14,176 names including tests at 53ab6a0.
Five type hashes differ because private constants include their defining
module path. The remaining two differences are generated universe names in
`BitComplexity.Wire.Route`. No hand-written statement changed.

The full build checks 142 guards and 165 anonymous examples. The axiom
audit checks 24,468 declarations including private and generated ones.
The increase of twelve comes from generated declarations under
`BitComplexity.Bit` after separating input arithmetic from machine proofs.
The guide check covers 10 snippets, 119 focused imports and 11 public roots.
See [verification](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/CONTRIBUTING.md#verification) for the commands.

## Earlier measurements

### Starting point at [e4a1dbf](https://github.com/maxov/lean-matrix-algs/commit/e4a1dbfc8abebf6fc17ac4629fa5d5ef7ae9c366)

I imported the seven public roots in a fresh Lean environment and walked the
module headers and constants. The roots reached 943 local modules, 13,931
named constants and 1,934 distinct immediate name prefixes. The count includes
generated declarations such as projections and equation lemmas and excludes
private, internal and macro-scoped names. Adding the test roots brought the
audit to 1,012 non-root files and 24,447 constants including private ones.
The full build, axiom check and all seven kernel replays passed.

| Public import | Local modules including root | Named constants | RAMLib modules | Embedded examples and guards |
|---|---:|---:|---:|---:|
| RAMLib | 51 | 659 | 51 | 0 |
| MatrixAlgorithms | 162 | 2,947 | 28 | 2 |
| GraphAlgorithms | 305 | 4,994 | 18 | 3 |
| BitComplexity | 78 | 1,618 | 20 | 3 |
| Discrepancy | 273 | 3,478 | 33 | 28 |
| UniformCut | 397 | 6,618 | 21 | 5 |
| NonuniformCut | 221 | 2,916 | 31 | 29 |

Rows overlap. Across the union, 66 anonymous checks in 11 files reached users.
Some named results, including the zero-, one- and two-step preconditioned
solver laws, were available only to users importing the regression suite.

## What a reader had to know

* **Find a definition.** Importing `MatrixAlgorithms.PairSums` gave
  `Vector.squaredDistance` but failed on `Vector.inner`. Finding the latter
  required looking in `VectorWork` alongside register proofs. The COO type
  came from `Sparse`, the input from `SparseInput`, and the result from
  `SparseWork`. The public spelling `signing_operatorNorm` lived in the
  entire discrepancy root. The pure Richardson estimate lived in
  `Convergence`, separate from both solver implementations.
* **Choose a contract.** Importing `SparseProduct` gave `COO.mul_apply` and
  the kernel, but both `COO.mv_run` and `COO.mv_sparse` failed to resolve.
  `mv_work` charges the encoded extent, whereas `mv_sparse` charges rows
  and stored entries. The initialized `mv_time` did not provide a call on
  live data. The exact kernel and the through-halt bound have different endpoints.
* **Build a composite.** The recommended `PlanSolver` reached `Plan` but
  lacked `Plan.shift`. Even `#check Plan.comp` silently printed
  `Function.comp Plan`. Discovering the constructors, their costs and
  one-shot query required tracing `OperatorAlgebra`, `OperatorCost` and
  `OperatorQuery`. The graph shifted solver imported the sparse application
  just for a shared normal equation construction.
* **Extend a proof.** Scalar reductions compete with direct kernel proofs,
  and compact leaf families with plans that allocate scratch. A contributor
  had to compare frame predicates, setup charges and word-width functions
  before choosing. Searching for `work` or `keep` alone gave 40 or 78
  exact final-component matches. 4,248 names had a different root from
  their module, chiefly `MatrixDiscrepancy` and `SC`.

## Trying the revised guide at [53ab6a0](https://github.com/maxov/lean-matrix-algs/commit/53ab6a067a8e9fda5fa6ac44d8a3bfc515684b11)

The [README](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/README.md) and [topic index](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/TOPICS.md) link to clients
with focused imports. I ran fourteen of these files individually with ordinary
`lake env lean` settings. Counts below include the selected module and
its local dependencies, excluding Lean, Mathlib and CSLib.

| Task | Starting import and difficulty | Current path | Local modules / RAMLib |
|---|---|---|---:|
| Dot product definition | `PairSums` missed `inner` | [Vector.Basic](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Matrix/Vector/Basic.lean) collects the pure functions | 2 / 0 |
| New reduction | `Reductions` via `PairReduction` (27 modules) | [Vector.Reduction](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Vector/Reduction.lean) compiles a new loss and proves a linear bound | 26 / 15 |
| Sparse matrix | `Sparse` lacked the bundled input and result | [COO.Basic](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Matrix/COO/Basic.lean) covers entries, result and row formula | 2 / 0 |
| Run a sparse product | `SparseProduct` stopped at a kernel. `SparseWork` (29 modules) required choosing between two size measures | [COO.MulVec](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Product/Sparse.lean) offers `mulVec_run` and `mulVec_work`. [Live call](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Product/LiveProduct.lean) extracts frame and exact count | 31 / 15 |
| Compose and query | `OperatorAlgebra` (52 modules) gave no single route from construction to execution | [Operator.Plans](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Operator/Composite.lean) composes dense and sparse plans, simplifies the price and runs a query | 52 / 17 |
| Iterate | `PlanSolver` (49 modules) lacked constructors | [Solver.Richardson](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Solver/Iteration.lean) solves a shifted system with a supplied diagonal | 61 / 17 |
| Bound the error | `Convergence` was already independent | [Solver.Convergence](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Solver/Convergence.lean) specializes the result to a diagonal system | 2 / 0 |
| Use a random guarantee | `FreivaldsSupply` (54 modules) includes a bit generator | [Freivalds.Law](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Matrix/Randomized.lean) pairs soundness and expected verifier cost for a supplied tape | 52 / 18 |
| Use graph energy | `Energy` (20 modules) included the scan | [Energy.Basic](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Energy/Basic.lean) gives the mathematics and cut specialization | 4 / 0 |
| Find a signing | `Discrepancy` (273 modules) for the public theorem | [Discrepancy.Signing.Existence](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Discrepancy/Signing.lean) gives the same theorem and supports a zero start | 17 / 0 |

These trials led to `Chain.of` for outer-first arguments, `shiftInput` to
supply the equality witness and `Solver.diagonalProblem` to retain the
vector dimension during elaboration. The [normal system](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/LinearSolvers/Plans/NormalWork.lean)
checks the latter with subtraction and the convergence theorem. The
[proof walkthrough](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/CONTRIBUTING.md#trace-a-sparse-runtime-result)
traces a runtime to the setup, scatter and halt instructions.

## What changed in the imports at 53ab6a0

| Public import | Local modules including root | Distinct names | RAMLib modules | Embedded examples and guards |
|---|---:|---:|---:|---:|
| RAMLib | 52 | 674 | 52 | 0 |
| MatrixAlgorithms | 170 | 3,002 | 28 | 0 |
| GraphAlgorithms | 310 | 5,027 | 18 | 0 |
| BitComplexity | 79 | 1,637 | 20 | 0 |
| Discrepancy | 274 | 3,515 | 33 | 0 |
| UniformCut | 404 | 6,675 | 21 | 0 |
| NonuniformCut | 223 | 2,994 | 31 | 0 |

The public union now reaches 952 modules and 13,991 distinct names.
The larger solver entry intentionally brings constructors, cost rules and
queries into scope. The operator interface works without a solver.
The graph shifted solver and sparse normal solver share the general
[normal construction](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Operator/Normal.lean) and
diagonal cost theorem. The graph import no longer depends on the sparse
application. See the [dependency map](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/DEPENDENCIES.md) for the library edges.

I compared [catalogs](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/scripts/Catalog.lean) from both revisions, first
with `--tsv`, then with `--tsv --tests`. Count names once per transitive
closure, since the same generated equation can appear in several modules.
439 retained public names changed defining module. The [15 names leaving
the public roots](MIGRATION.md#focused-imports-and-tests) are example
fixtures. With tests included, all 14,117 original names remain available.
The only type hash changes were compiler-generated `Box.distSq.eq_1` and
`Solver.Checks.half.eq_1`. Lean accepted both original equations directly.
Unfolding `Box.distSq` now exposes `Vector.squaredDistance`. The hash comparison only flags changes for review.

The libraries retain 142 `#guard` commands and now have 165 anonymous
examples, up from 137. The full build includes all test roots. The axiom
audit covered 1,056 non-root files and 24,456 declarations including private
ones. For repeatable checks see [verification](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/CONTRIBUTING.md#verification).

Kernel replay passed for each library with its test root and local
dependencies. Counts overlap because the higher libraries use lower ones.

| Library | Modules replayed before | Modules replayed after |
|---|---:|---:|
| RAMLib | 56 | 57 |
| MatrixAlgorithms | 183 | 212 |
| GraphAlgorithms | 318 | 325 |
| BitComplexity | 82 | 86 |
| Discrepancy | 286 | 290 |
| UniformCut | 409 | 419 |
| NonuniformCut | 232 | 237 |

## Remaining differences

The directory refactor moved `SparseProduct` under `COO`. The suffix
`_time` alone still does not specify whether a theorem describes a block or a
halted program. Many register helpers are still transitively visible.
Use the documented [entry points](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/TOPICS.md) and inspect the execution
predicate. The namespaces `SC` and `MatrixDiscrepancy` remain in use to
preserve existing proofs.

# Contributing a verified algorithm

## Choose the result first

Find the closest contract in the [topic index](docs/TOPICS.md). To locate
a declaration when you only know part of its name, build once and run

```sh
lake env lean --run scripts/Catalog.lean mulVec
lake env lean --run scripts/Catalog.lean --math convergence
lake env lean --run scripts/Catalog.lean --tests Preconditioned two
```

The first column gives the defining module. The second command searches only
`AlgorithmMath`. The last command includes tests and
requires both substrings. For an import and namespace inventory,
`lake env lean --run scripts/Catalog.lean --tsv > /tmp/catalog.tsv` emits
direct dependencies and named constants. Use the [dependency map](docs/DEPENDENCIES.md)
to select a public import, then inspect the full type with Lean's `#check`.

## Where to put a change

Find the topic in the [source maps](README.md#library-guides). Add a file
under `Library/Topic/` when it provides a distinct contract. Import the
specific dependencies you use. A typical new operation follows
[`COO.Basic`](AlgorithmMath/Matrix/COO/Basic.lean) for the mathematics,
[`COO.Input`](MatrixKernels/COO/Input.lean) for encoding, and
[`COO.MulVec`](MatrixKernels/COO/MulVec.lean) for the execution API.
Reuse the existing files when the new theorem concerns the same operation.

Make a machine-independent result reachable from `AlgorithmMath/Subject.lean`.
For instance, put a new vector identity in `AlgorithmMath/Matrix/Vector/`
and expose it from [Matrix.lean](AlgorithmMath/Matrix.lean). Keep its
machine proof under `MatrixKernels/Vector/`. Use `LinearSolvers/` for
algorithms that iterate these operations. Keep `MatrixAlgorithms` as
the declaration namespace across all three layers.
Make the implementation reachable from `Library.lean`. Importing the final
module in a chain suffices. Reserve the broad imports for clients. The
[audit](Audit.lean) follows imports in both directions to check coverage
and keep the mathematical entry points independent of machine semantics.

| Task | Starting point | What to prove |
|---|---|---|
| Mathematical lemma | Beside [vector definitions](AlgorithmMath/Matrix/Vector/Basic.lean), [elimination](AlgorithmMath/Matrix/Elimination/Basic.lean), [graph laws](AlgorithmMath/Graph/Core/Basic.lean) or the relevant pure model | State the result in terms of vectors, matrices or finite sets. |
| Binary vector reduction | [Reduction example](AlgorithmTests/Matrix/Vector/Reduction.lean) and [scalar compiler](MatrixKernels/Vector/Scalar.lean) | State the summand and obtain a `Scalar` using `compile_scalar`. For an unsupported primitive, prove `Kernel.Binary` including its register frame. Use `sum_call`, `sum_run`, `sum_work`. |
| Stored operator | [Families](MatrixKernels/Operator/Family.lean) and [transpose](MatrixKernels/Operator/Adjoint.lean) | Specify the shape, injective cell encoding, action, query price and one block. Prove `Implements` at arbitrary bases. Lift with `.plan`. |
| Composite or solver | [Operator.Plans](MatrixKernels/Operator/Plans.lean) and [correction example](AlgorithmTests/Matrix/Tutorial.lean) | Compose certified plans. Prove action and price equations. Use `Solver.solve_time` or the sharper trajectory budget. Keep convergence hypotheses in the mathematical proof. |
| New kernel | [Algebraic.Negation](RAMLib/Algebraic/Negation.lean), [routine API](RAMLib/Algebraic/Routine.lean) and [loop rules](RAMLib/GenericRAM/Loop.lean) | Specify representations and effects before choosing instructions. Charge setup, copies, conversions and final output. |
| Application | [COO](LinearSolvers/Plans/NormalWork.lean) or [incidence](GraphAlgorithms/Solver/ShiftedLaplacian.lean) instance | Put shared constructions in the lowest applicable library. State data assumptions, preparation and any conditional or probabilistic guarantees separately. |

Prefer a file for a coherent concept. Keep a single definition with its
mathematical laws. Put layouts and proofs of register updates in a separate
module when other algorithms share those steps. Keep proof-only helpers
`private` when clients have no use for them. Avoid imports of a library root
inside the libraries. Choose [the appropriate representation](docs/DEPENDENCIES.md#choosing-an-interface)
before reusing a proof.

## Conventions for new APIs

Use a namespace matching the topic. Use lower camel case for a new function
and Lean theorem names such as `mulVec_eq`, `mulVec_call`, `mulVec_run` and
`mulVec_work`. Put the object first for dot notation, infer dimensions and
width when possible, then take data and evidence. State the conclusion about
the mathematical function. Keep program and encoding details at the layer
where they are relevant.

* Use `_spec` for a block contract, `_call` for live state and `_run` for
  execution through halt. A `Realizes` premise can require an initial state.
  Record the actual frame and separate transient writes from final equality.
* Use `_exact` only with an exact execution count. A formula for a budget is
  an equality about that budget. State upper bounds with ≤ and give the
  size and width functions with `_work`. Label expectations, success
  probabilities and conditional results with their assumptions.
* A new program should have a single instruction list across all sizes.
  Show a sufficient width exists, then handle every allowed fitting width.
  For a search result use `Solves` and a relation on answers.
* Before merging proofs, compare field, encoding, start state, allowed
  aliasing, returned registers, writes, width, cost and halt. Preserve
  existing public names with an alias and a dated deprecation when renaming.
  If a module moves, update the [migration guide](docs/MIGRATION.md) and
  [import table](docs/imports.tsv). Point every old path directly to the
  current module so the migration runs in one pass.

## Trace a sparse runtime result

1. [COO.Basic](AlgorithmMath/Matrix/COO/Basic.lean) proves `mul_apply` by
   exchanging finite sums. An additional stored entry at the same coordinate
   contributes another term.
2. [COO.Input](MatrixKernels/COO/Input.lean) decodes the prefix.
   [COO.Layout](MatrixKernels/COO/Layout.lean) finds the vector and the first
   free cell. No data have been overwritten.
3. [COO.Kernel](MatrixKernels/COO/Kernel.lean) proves
   `product_spec`. It initializes the output, then scatters each contribution.
   The kernel takes exactly 4m + 16z + 7 instructions.
4. [COO.MulVec](MatrixKernels/COO/MulVec.lean) proves `setup_spec`
   in 17 instructions. `mulVec_call` composes both exact runs and preserves
   memory outside the result. With room for labels, `mulVec_exact` adds the
   halt instruction to give exactly 4m + 16z + 25.
   `mulVec_time` specializes the block bound to initialized input.
   `mulVec_run` applies [Realizes.executesSlice](RAMLib/Algebraic/Function.lean)
   and includes halt. `mulVec_work` uses `workAt` to separate the address
   space from the amount of work.
5. Compare the [live prefix](AlgorithmTests/Matrix/Product/LiveProduct.lean),
   [client API](AlgorithmTests/Matrix/Product/Sparse.lean) and
   [duplicate and empty-column cases](AlgorithmTests/Matrix/Product/SparseCases.lean).

## Verification

Import a production file from its topic or library root. Put new regression
and guide clients in `AlgorithmTests/Subject/Name.lean`, with a focused import and
an `example` or `#guard`. Import the file from `AlgorithmTests/Subject.lean`.
Keep broadly useful named proofs in production. Cover empty dimensions,
repeated entries, ties, failure branches, dirty scratch and limiting widths
where they affect the contract. Link the smallest useful example from the
topic index. The [Lake configuration](lakefile.toml) builds `AlgorithmTests` by default.

During development, build a target and try its client independently.

```sh
lake build MatrixKernels.COO.MulVec
lake env lean AlgorithmTests/Matrix/Product/Sparse.lean
lake build AlgorithmTests.Matrix
```

With Python 3.11 or later, run `bash scripts/verify.sh` from the checkout root for a full check.
The [audit](Audit.lean) checks every library source, import boundaries and
transitive axioms including private declarations. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. The [guide checker](scripts/check-tutorials.py)
runs independent snippets, checks the topic and umbrella imports and validates the source
maps and migration table. The [patch generator](UPSTREAM.md#reproduce-the-patch)
type-checks the two standalone Frontier candidates. [Replay](Replay.lean)
imports each library in turn, including the test target, and rechecks local declarations in a
fresh kernel environment containing external dependencies. To isolate one
library, run `lake env lean --run Replay.lean MatrixKernels`.

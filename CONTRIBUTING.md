# Contributing a verified algorithm

## Choose the result first

Find the closest contract in the [topic index](docs/TOPICS.md). To locate
a declaration when you only know part of its name, build once and run

```sh
lake env lean --run scripts/Catalog.lean mulVec
lake env lean --run scripts/Catalog.lean --tests Preconditioned two
```

The first column gives the defining module. The second command searches test
roots too and requires both substrings. For an import and namespace inventory,
`lake env lean --run scripts/Catalog.lean --tsv > /tmp/catalog.tsv` emits
direct dependencies and named constants. Use the [dependency map](docs/DEPENDENCIES.md)
to select a public import, then inspect the full type with Lean's `#check`.

## Where to put a change

| Task | Starting point | What to prove |
|---|---|---|
| Mathematical lemma | Beside [vector definitions](MatrixAlgorithms/Vector/Basic.lean), [elimination](MatrixAlgorithms/Elimination/Basic.lean), [graph laws](GraphAlgorithms/Basic.lean) or the relevant pure model | State the result in terms of vectors, matrices or finite sets. Add a new independent entry to the math list in [Audit.lean](Audit.lean). |
| Binary vector reduction | [Reduction example](MatrixAlgorithms/Tests/Reduction.lean) and [scalar compiler](MatrixAlgorithms/Scalar.lean) | State the summand and obtain a `Scalar` using `compile_scalar`. For an unsupported primitive, prove `Kernel.Binary` including its register frame. Use `sum_call`, `sum_run`, `sum_work`. |
| Stored operator | [Families](MatrixAlgorithms/Operator/Family.lean) and [transpose](MatrixAlgorithms/Adjoint.lean) | Specify the shape, injective cell encoding, action, query price and one block. Prove `Implements` at arbitrary bases. Lift with `.plan`. |
| Composite or solver | [Plans](MatrixAlgorithms/Operator/Plans.lean) and [correction example](MatrixAlgorithms/Tutorial.lean) | Compose certified plans. Prove action and price equations. Use `Solver.solve_time` or the sharper trajectory budget. Keep convergence hypotheses in the mathematical proof. |
| New kernel | [Negation](RAMLib/Algebraic/Negation.lean), [routine API](RAMLib/Algebraic/Routine.lean) and [loop rules](RAMLib/GenericRAM/Loop.lean) | Specify representations and effects before choosing instructions. Charge setup, copies, conversions and final output. |
| Application | [COO](MatrixAlgorithms/NormalWork.lean) or [incidence](GraphAlgorithms/ShiftedLap.lean) instance | Put shared constructions in the lowest applicable library. State data assumptions, preparation and any conditional or probabilistic guarantees separately. |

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
  Keep forwarding files and update the [migration guide](docs/MIGRATION.md).

## Trace a sparse runtime result

1. [COO.Basic](MatrixAlgorithms/COO/Basic.lean) proves `mul_apply` by
   exchanging finite sums. An additional stored entry at the same coordinate
   contributes another term.
2. [SparseInput](MatrixAlgorithms/SparseInput.lean) decodes the prefix.
   [Layout](MatrixAlgorithms/COO/Layout.lean) finds the vector and the first
   free cell. No data have been overwritten.
3. [SparseProduct](MatrixAlgorithms/SparseProduct.lean) proves
   `product_spec`. It initializes the output, then scatters each contribution.
   The kernel takes exactly 4m + 16z + 7 instructions.
4. [COO.MulVec](MatrixAlgorithms/COO/MulVec.lean) proves `setup_spec`
   in 17 instructions. `mulVec_call` composes both exact runs and preserves
   memory outside the result. With room for labels, `mulVec_exact` adds the
   halt instruction to give exactly 4m + 16z + 25.
   `mulVec_time` specializes the block bound to initialized input.
   `mulVec_run` applies [Realizes.executesSlice](RAMLib/Algebraic/Function.lean)
   and includes halt. `mulVec_work` uses `workAt` to separate the address
   space from the amount of work.
5. Compare the [live prefix](MatrixAlgorithms/Tests/LiveProduct.lean),
   [client API](MatrixAlgorithms/Tests/Sparse.lean) and
   [duplicate and empty-column cases](MatrixAlgorithms/SparseChecks.lean).

## Verification

Import a production file from its topic or library root. Put new regression
and guide clients in `Library/Tests/Name.lean`, with a focused import and
an `example` or `#guard`. Import the file from `Library/Tests.lean`.
Keep broadly useful named proofs in production. Cover empty dimensions,
repeated entries, ties, failure branches, dirty scratch and limiting widths
where they affect the contract. Link the smallest useful example from the
topic index. The [Lake configuration](lakefile.toml) builds both roots.

During development, build a target and try its client independently.

```sh
lake build MatrixAlgorithms.COO.MulVec
lake env lean MatrixAlgorithms/Tests/Sparse.lean
lake build MatrixAlgorithms.Tests
```

Run `bash scripts/verify.sh` from the checkout root for a full check.
The [audit](Audit.lean) checks every library source, import boundaries and
transitive axioms including private declarations. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. The [guide checker](scripts/check-tutorials.py)
runs independent snippets and checks the topic imports. [Replay](Replay.lean)
imports each library with its tests and rechecks local declarations in a
fresh kernel environment containing external dependencies. To isolate one
library, run `lake env lean --run Replay.lean MatrixAlgorithms`.

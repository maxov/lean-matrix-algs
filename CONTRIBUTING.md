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
`Theory`. The last command includes tests and examples and
requires both substrings. For an import and namespace inventory,
`lake env lean --run scripts/Catalog.lean --tsv > /tmp/catalog.tsv` emits
direct dependencies and named constants. Use the [dependency map](docs/DEPENDENCIES.md)
to select a public import, then inspect the full type with Lean's `#check`.

## Compose existing algorithms

Start with [alternating corrections](Examples/Alternating.lean) for a
deterministic program or [batch routing](Examples/Congestion.lean) for a
randomized construction shared by many queries.

1. Write the mathematical operation and state the answer. Separate the
   hypotheses for accuracy from those needed to execute. In the alternating
   solver, the second correction uses the residual after the first one.
   Only the error theorem assumes the two contractions.
2. Specify the input encoding, outputs and data the caller will reuse.
   For each component find its action and price. Add setup, moves, tests,
   conversions and halt to the instruction count where incurred. State
   which inputs are already present. The alternating solver takes two
   encoded copies each of A and R. Its time bound starts there.
3. Prove the loop invariant or the algebraic identity linking the operation
   to the components. Check the width, peak live space and program
   uniformity required by the chosen contract. For random choices, identify
   the event that covers all later queries. Track time and failure mass
   separately, including the time spent on unsuccessful paths.
4. Hide the implementations with `attribute [local irreducible]` and check
   the client again. If a layout leaks through, strengthen the component's
   postcondition to say what survived. Put the proof about registers,
   offsets and scratch space beside the code that owns them.

See the [before and after proofs](docs/ARCHITECTURE.md) for the transition
from one round to a complete hierarchy and for examples of costs that stay
with the caller.

## Where to put a change

Choose a directory by the guarantee a caller can use.

* **Foundations** contains shared mathematics independent of execution.
* **Computation** extends Frontier locally. Check the pinned execution,
  encoding and control rules before adding a lemma. Keep the direction
  from generic record operations to algorithms on records.
* **Algorithms** owns mathematical data, representation laws, paid kernels
  and reusable solvers. Publish action and cost lemmas so clients can
  reason about a program without unfolding it.
* **Applications** owns reduction-specific choices, accuracy budgets,
  initialization and final guarantees.

Before adding a generic rule, look for a [Frontier result](UPSTREAM.md)
and a second client in another subject. A rule about a pivot or a matrix
row belongs beside those algorithms, even when many variants use it.

Find the topic in the [source maps](README.md#library-guides). Add a file
under `Algorithms/Subject/Topic/` when it provides a distinct contract. Import the
specific dependencies you use. A typical new operation follows
[`COO.Basic`](Algorithms/Matrix/Sparse/MulVec/Theory.lean) for the mathematics,
[`COO.Input`](Algorithms/Matrix/Sparse/Encoding.lean) for encoding, and
[`COO.MulVec`](Algorithms/Matrix/Sparse/MulVec.lean) for the execution API.
Reuse the existing files when the new theorem concerns the same operation.

Place machine-independent proofs under a `Theory` component of the topic,
such as `Algorithms/Matrix/Vector/Theory/`. Use `Foundations/` for
shared mathematical prerequisites. Run `python3 scripts/roots.py` to expose
new files through their subject and the independent theory import.
See the [boundaries](docs/DEPENDENCIES.md) for allowed dependencies.

| Task | Starting point | What to prove |
|---|---|---|
| Mathematical lemma | Beside [vector definitions](Algorithms/Matrix/Vector/Theory.lean), [elimination](Algorithms/Matrix/Elimination/Theory.lean), [graph laws](Algorithms/Graph/Basic/Theory.lean) or the relevant pure model | State the result in terms of vectors, matrices or finite sets. |
| Binary vector reduction | [Reduction example](Tests/Matrix/Vector/Reduction.lean) and [scalar compiler](Algorithms/Matrix/Vector/Scalar.lean) | State the summand and obtain a `Scalar` using `compile_scalar`. For an unsupported primitive, prove `Kernel.Binary` including its register frame. Use `sum_call`, `sum_run`, `sum_work`. |
| Stored operator | [Families](Algorithms/Matrix/Operator/Family.lean) and [transpose](Algorithms/Matrix/Operator/Adjoint.lean) | Specify the shape, injective cell encoding, action, query price and one block. Prove `Implements` at arbitrary bases. Lift with `.plan`. |
| Composite or solver | [Operator.Plans](Algorithms/Matrix/Operator/Plans.lean) and [correction example](Tests/Matrix/Tutorial.lean) | Compose certified plans. Prove action and price equations. Use `Solver.solve_time` or the sharper trajectory budget. Keep convergence hypotheses in the mathematical proof. |
| New kernel | [Algebraic.Negation](Computation/Algebraic/Negation.lean), [routine API](Computation/Algebraic/Routine.lean) and [loop rules](Computation/RAM/Loop.lean) | Specify representations and effects before choosing instructions. Charge setup, copies, conversions and final output. |
| Application | [COO](Algorithms/Solvers/Richardson/NormalWork.lean) or [incidence](Algorithms/Laplacian/Solve/Solver/ShiftedLaplacian.lean) instance | Put shared constructions in the lowest applicable library. State data assumptions, preparation and any conditional or probabilistic guarantees separately. |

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

1. [COO.Basic](Algorithms/Matrix/Sparse/MulVec/Theory.lean) proves `mul_apply` by
   exchanging finite sums. An additional stored entry at the same coordinate
   contributes another term.
2. [COO.Input](Algorithms/Matrix/Sparse/Encoding.lean) decodes the prefix.
   [COO.Layout](Algorithms/Matrix/Sparse/Layout.lean) finds the vector and the first
   free cell. No data have been overwritten.
3. [COO.Kernel](Algorithms/Matrix/Sparse/MulVec/Kernel.lean) proves
   `product_spec`. It initializes the output, then scatters each contribution.
   The kernel takes exactly 4m + 16z + 7 instructions.
4. [Correctness](Algorithms/Matrix/Sparse/MulVec/Correctness.lean) proves `setup_spec`
   in 17 instructions. `mulVec_call` composes both exact runs and preserves
   memory outside the result. With room for labels, `mulVec_exact` adds the
   halt instruction to give exactly 4m + 16z + 25.
   `mulVec_time` specializes the block bound to initialized input.
   `mulVec_run` applies [Realizes.executesSlice](Computation/Algebraic/Function.lean)
   and includes halt. `mulVec_work` uses `workAt` to separate the address
   space from the amount of work.
5. Compare the [live prefix](Tests/Matrix/Product/LiveProduct.lean),
   [client API](Tests/Matrix/Product/Sparse.lean) and
   [duplicate and empty-column cases](Tests/Matrix/Product/SparseCases.lean).

## Verification

Import a production file from its topic or library root. Put new regression
and guide clients in `Tests/Subject/Name.lean`, with a focused import and
an `example` or `#guard`. Import the file from `Tests/Subject.lean`.
Keep broadly useful named proofs in production. Cover empty dimensions,
repeated entries, ties, failure branches, dirty scratch and limiting widths
where they affect the contract. Link the smallest useful example from the
topic index. The [Lake configuration](lakefile.toml) builds `Tests` by default.

During development, build a target and try its client independently.

```sh
lake build Algorithms.Matrix.Sparse.MulVec
lake env lean Tests/Matrix/Product/Sparse.lean
lake build Tests.Matrix
```

With Python 3.11 or later, run `bash scripts/verify.sh` from the checkout root for a full check.
The [audit](Audit.lean) checks every library source, import boundaries and
transitive axioms including private declarations. Only `propext`,
`Classical.choice` and `Quot.sound` are allowed. The [guide checker](scripts/check-tutorials.py)
runs independent snippets, checks focused imports, public roots and migrated clients,
and validates the source maps. Register the public results a new worked example
uses in [the client check](scripts/check_clients.py). It follows compiled
references, including those in private helpers. The [patch generator](UPSTREAM.md#reproduce-the-patch)
type-checks the two standalone Frontier candidates. [Replay](Replay.lean)
imports all libraries, including tests and examples, and rechecks local declarations in a
fresh kernel environment containing external dependencies. To isolate one
library, run `lake env lean --run Replay.lean Matrix`.

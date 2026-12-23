# Computation

The Computation library uses the `RAMLib` namespace for proving that a fixed [CSLib Frontier program](https://github.com/cslib-community/cslib-frontier/blob/552d1a36b4bb772c8cdf26274efcee06ea9d190d/CslibFrontier/Computability/GenericRAM/Structured.lean) implements an ordinary function within a given instruction budget. It builds independently of the matrix, graph and research libraries.

```sh
lake build Computation
lake env lean --run Replay.lean Computation
```

## Choose a contract

Frontier defines code and execution. Use its `ExecWithin.seq`, `.mono` and
loop potential rules directly. The local interfaces attach observations to
that same execution.

* Use [Realizes](RAM/Realization.lean) for a function on represented values.
  A call can start with arbitrary scratch. `Realizes.view` uses the original
  input, result and final effect to reinterpret the output in place.
* Use [Solves](RAM/Composition.lean) for a relation when one answer is valid
  across all admitted starts. Use a direct theorem if the witness depends on
  the start or a continuation needs the intermediate state.
* Pass a [Routine](RAM/Routine.lean) when the caller chooses an implementation.
  A view is free. An adapter that moves data has a program and a price.
* Use [Frame](Memory/Frame.lean) for final agreement, [WritesIn](RAM/Access.lean)
  for intermediate stores, [Footprint](Memory/Footprint.lean) for replay and
  [Clock.Checked](RAM/Iterations.lean) for peak storage across execution prefixes.

[Storage](Storage/) adds journaling and exchange on top of records.
[Bits](Bits/) models bit costs and simulation. It is independent of
[Random](Random/), which supplies sampling and online execution.
[Parameters](Parameters/) compiles dimension-dependent programs and may
use the online rules. Import individual modules for a small proof.

## Source map

| Task | Where to look |
|---|---|
| Prove termination or a probability estimate | Start with [a decreasing rank](../Foundations/Recursion/TailRec.lean). [Program](Program/) lifts recursion and instruction-set maps to programs. [Probability](../Foundations/Probability/) handles conditional bounds and rejection. Start with [Math](../Foundations.lean) for the machine-independent results. |
| Prove a live subroutine | [RAM](RAM/) connects execution to results, frames, composition, register renaming and loops. Begin with [Realization](RAM/Realization.lean). |
| Work with field values | [Algebraic](Algebraic/) covers arithmetic, arrays, scratch allocation and assembled programs. [Negation](Algebraic/Negation.lean) is a complete example. |
| Compile one program for all input sizes | [Parameters](Parameters/) supports runtime literals, counters and [online simulation](Random/Online/Simulation/). |
| Compile a scalar expression | [Formula](Algebraic/Formula/Compile.lean) gives exact costs, register bounds and memory preservation. The [approximation library](../Algorithms/Numerics/Approximation/) uses [integrated series](../Algorithms/Numerics/Approximation/Primitive.lean) to supply two unary routines. |
| Update a field array | [Unary.map_spec](Algebraic/Formula/Map.lean) runs a unary routine such as [dyadic square root](../Algorithms/Numerics/Approximation/Root.lean) in place. |
| Build loop counters | [StrictLog](IntegerSearch/StrictLog.lean) handles strict powers of two. [WordCeil](IntegerSearch/WordCeil.lean) returns a ceiling as a word. |
| Decode finite random words | [Inverse sampling](Random/Sampling/Inverse/Array.lean) runs a CDF formula at dyadic search points and updates an array in place. |
| Build or traverse records | [Record](Record/) handles fixed and variable lengths. [Traversal](../Algorithms/Structures/Traversal/) provides buckets, links, stacks and discovery marks. |
| Track components | [Find](../Algorithms/Structures/Traversal/UnionFind.lean), [union by size](../Algorithms/Structures/Traversal/Union.lean) and [component masks](../Algorithms/Structures/Traversal/Component.lean) use one tagged word per item. |
| Assign consecutive identifiers | [Rank.program_spec](../Algorithms/Structures/Traversal/Rank.lean) replaces values inside an open interval by their scan ranks and marks rejected entries with a sentinel. |
| Move and transform arrays | [CopySlice](Algebraic/CopySlice.lean) transfers a mixed array. [MapPair](Algebraic/MapPair.lean) writes two field arrays from a variable-cost scalar computation. |
| Maintain an indexed path | [Balanced trees](../Foundations/Sequence/) support weighted paths. [Sequence](../Algorithms/Structures/Sequence/) implements updates. [SpineJoin](../Algorithms/Structures/Sequence/SpineJoin.lean) uses [Unwind](Program/Unwind.lean) to run the two traversal loops. |
| Round or change fields | [IntegerSearch](IntegerSearch/) gives ordered-field rounding. [Rational](Rational/) transports an execution between fields. [Denominator](../Algorithms/Numerics/Denominator/) extracts a reduced denominator. |
| Draw fresh randomness during execution | [Randomness](Random/) includes finite tapes and online draws. [Online](Random/Online/) provides the execution model. [Online.Contract](Random/Online/Contract.lean) covers exact limiting laws, termination, costs and deadlines. [Weighted](Random/Online/Weighted/Cost.lean) samples arbitrary nonnegative real weights of positive sum. [Guide](../docs/EXACT_RANDOMNESS.md). |
| Fill a table during a call | [Buffer.fill_spec](Random/Online/Buffer.lean) composes a loop of source requests and stores with any continuation. [Contract.event](Random/Online/Event.lean) charges timeout as failure. |
| Run a randomized algorithm | [Client.verify](Random/Sampling/Words/Client.lean) combines generated words or fair bits with a clocked program. [Adaptive.law](Random/Sampling/Adaptive.lean) measures early stopping. [Guide](../docs/DISCRETE_RANDOMNESS.md). |
| Sample weighted outcomes | [Weighted](Random/Sampling/Weighted/Law.lean) accepts nonnegative weights and reports ambiguous prefixes. [Prefix](Random/Sampling/Prefix.lean) gives the exact law and expected queries with adaptive fair bits. |
| Simulate a machine | [Compilation](Bits/Compilation/) lowers rational RAM programs to wires and tapes. [Turing](Bits/Turing/) supplies reusable tape edits. See the [dot product](../Algorithms/Matrix/DotProduct/README.md) for a client. |
| Bound peak memory | [Memory](Memory/) covers frames, scratch and footprints. [Clock.loop](Memory/Peak.lean) charges retained cells and one iteration of transient storage. |
| Consume random bits | [Sampling](Random/Sampling/) separates [supply](Random/Sampling/SharedTape.lean), [execution](Random/Sampling/Work.lean) and [law](Random/Sampling/Law.lean). |

[Mathematics](../Foundations.lean) · [Public root](../Computation.lean) · [Tests](../Tests/Foundations/) · [Project index](../docs/TOPICS.md)

## Verify a new function

Import [`Computation.Algebraic.Negation`](Algebraic/Negation.lean) and follow `RAMLib.Algebraic.Negation.opposite_work`. The entire example uses Frontier's `Code`, assembler, execution and complexity definitions. Run it with `lake env lean Computation/Algebraic/Negation.lean` after building the library.

1. **Choose the mathematical function and the external encoding.** Here `opposite (x : ℝ) := -x`. Frontier's `encReal` puts x in one field cell. Use `entry` to state that memory address 0 contains x and register 0 contains the word zero. The other register is free for scratch.
2. **Prove one instruction at a time.** `load_spec` uses `exec_read` to prove a load into register 1. Its address fits at every width and a field value is admissible. `negate_spec` uses Frontier's weakest precondition to establish the new value in the same register. Each can only change register 1.
3. **Connect the calls.** `load_spec.compFrame negate_spec` supplies the exact intermediate state to the negation. Compose with `storeScalar 0 1` to write the answer and obtain `slice 0 encReal`. It certifies the pointer, length, contents and admissibility. The block costs at most three steps and changes at most register 1 and cell 0.
4. **Prove the external theorem.** `program_spec.work` needs a word bound for the labels, a proof of `entry` on `State.initList`, and the numerical bound including halt. Two bits suffice for labels 0 through 3. The resulting theorem is `RealComputableInO opposite (fun _ => 1)` with constant 4. Its witness is one assembled program for every real input and every admitted fitting width.

[Tests.Foundations.Regression](../Tests/Foundations/Regression.lean) checks failure cases separately. An incorrect address tag can fault. Storing a value back unchanged still requires write permission. Omitting an instruction from a tight budget breaks the contract.

For a variable-size example, [flow energy](../Algorithms/Graph/Energy/Flow.lean) starts from the ordinary function $\sum_i R_i f_i^2$. The [scalar compiler](../Algorithms/Matrix/Vector/Scalar.lean) derives two multiplications and a `Kernel.Binary` proof for [the pair reduction](../Algorithms/Matrix/Vector/Reduction.lean). It supplies both vector reads, iteration, the sum, and scalar output. The resulting bound is $10m+11$ through halt, including empty inputs. [Graph energy](../Algorithms/Graph/Energy/Work.lean) instead uses indexed reads and a custom invariant. Its setup costs 8, its loop costs at most $m(15+2)+2$, and the store and halt cost one each.

## Compile runtime parameters

Import [Computation.Parameters](Parameters.lean). A [context](Parameters/Eval.lean) specifies an input size and a fixed bank of word arguments. Use `RAMLib.Parameters.Word` for polynomially bounded natural numbers and `RAMLib.Parameters.Field` for rational literals. Their evaluation preserves memory and the registers below the destination.

* For deterministic code, describe the varying literals with [Template](Parameters/Template.lean). [Template.compile](Parameters/Compile.lean) gives a single block for all parameter values with enough scratch registers.
* For programs that draw fresh bits, combine the [Uniform rules](Parameters/Online.lean). [Uniform.sequence](Parameters/Counter.lean) evaluates a logarithmically bounded repetition count once. Its body has access to the loop index. The [counter regression](../Tests/Foundations/Parameters.lean) includes zero iterations.
* The [simulation](Random/Online/Simulation/) transfers a deadline failure bound after accounting for initialization and per-step costs. The [cut program](../Applications/Cut/Uniform/Fixed/Program.lean) uses two compiled blocks with different argument banks.

For literals that depend only on the initial arguments, cache their values
in a fixed number of extra registers. A read then takes one instruction,
even inside nested loops. The cache costs one polylogarithmic initialization
per invocation. Choose the rule by the type of the continuation.

| Continuation | Rule and client |
|---|---|
| Deterministic block with a known execution bound | [Template.costed](Parameters/Cache/CPU.lean) adds setup to the source bound. The [flow driver](../Algorithms/Graph/MaxFlow/Fixed/Program.lean) uses it after sampling the hierarchy signs. |
| Online block with draws, branches or loops | [Cached.costed](Parameters/Cache/Online.lean) produces one fixed block and separates the literal count from the exponent in its time bound. |
| CPU stages and sampled word tables with a bit budget | [Metered.compile](Parameters/Cache/Metered.lean) also bounds every execution prefix. [Sparsification](../Algorithms/Laplacian/Sparsification/Metered.lean) composes three tables. |

For a metered program, state the word-width preconditions as a predicate
on the input parameters and width. Prove that each table fits memory and
its radix fits a word. A table of n words of b bits contributes bn
requests. Use `Metered.seq` to add contributions and `Metered.gated`
when a deterministic parameter test bypasses a sampler. The bit proof
uses [register preservation](Random/Online/Between.lean) along arbitrary
prefixes, so it continues to apply if a solve later faults or times out.
The separate simulation proves the success probability at the chosen
deadline.

## Scalar routines

[Algebraic.Order](Algebraic/Order.lean) proves that `takeMin` and `takeMax` each cost two instructions over a linearly ordered field with a total comparison. The branch either copies the new value or jumps over the copy. Both paths preserve memory and all other registers. The same operations work for the rational model and Frontier’s exact-real RAM.

[`checkedDiv`](Algebraic/Arithmetic.lean) implements field division in four instructions, including the zero test. It returns zero and sets a field flag to one when the divisor is zero. Otherwise it performs the RAM division and clears the flag. The flag needs its own register. [Pointwise division](../Algorithms/Matrix/Vector/Pointwise.lean) uses the quotient on both paths.

[IntegerSearch.Rounded](IntegerSearch/Rounded.lean) computes the natural ceiling of a field element and the integer square root of a natural supplied in a field register. Choose seven distinct registers via an embedding `Fin 7 ↪ Fin r`. Slot 0 holds the input and slot 3 receives the result. Doubling and halving take logarithmic time in the result plus one and require no memory. The size of the result does not constrain the address width. The [checks](../Tests/Foundations/IntegerSearch.lean) include a square root of 1,000,000 under a six-bit word setting.

[Denominator.work](../Algorithms/Numerics/Denominator/Work.lean) recovers the reduced denominator from a single rational field cell. At each step the distance to the nearest integer preserves the denominator, and inversion of a nonzero distance reduces it by at least a factor of two. The accumulated product of these inverses gives the answer. For $b$ equal to the ceiling logarithm of the larger of the denominator and the rounded-up absolute input, the bound including halt is $26(b+1)^2$. This counts rational RAM instructions. It makes no claim about the bit cost of field arithmetic.

## Composing two implementations

Use [RAMLib.Routine](RAM/Routine.lean) to keep the program, price, effect and `Realizes` proof together. An existing proof `h` gives `h.routine`. Matching representations compose with `p.andThen q`, at price T(x) + U(f(x)). For a different intermediate representation use `p.via adapter q`, which adds adapter.cost(f(x)). The adapter implements the identity on the mathematical value. A proof that the representations already agree gives `Routine.view` at zero cost. `via_bound` combines monotone bounds on conversion and consumer costs with an upper bound on the size of f(x).

[Source and Target](Algebraic/Routine.lean) supply the initial-state proof and output convention once. For a linked routine p, use `p.call` inside a program, `p.run src dst` through halt, `p.uniform src dst` for a single executable and `p.work src dst` for big O. The code determines the label width. The source supplies the memory width. All widths additionally require a fitting encoded input, and the uniform proof includes existence of an admissible width. The [stored pair example](../Algorithms/Matrix/Vector/StoredPair.lean) pays five instructions to recover live pointers. The [batch solver](../Algorithms/Matrix/Elimination/BatchSolve.lean) overwrites its first matrix with an inverse, then calls the unchanged product routine.

[Registers.rename](RAM/Registers.lean) embeds a routine in any injective selection of caller registers. The callee sees the same memory. `Registers.realizes` transports its contract and maps the register frame to those slots. `Registers.call` keeps every register outside the image unchanged. Renaming changes neither the program length nor the execution count. [Registers.invokeWith](RAM/Invoke.lean) passes selected saved registers to a subroutine, charging a copy for each argument. [Clock.counted](RAM/Counted.lean) combines an index invariant with a bound on cells changed during a single iteration. [Algebraic.slice.checked](Algebraic/Checked.lean) carries the resulting space bound through halt. The [regression](../Tests/Foundations/Regression.lean) places a two-register routine in slots 1 and 3 of a four-register caller.

[Spill.runSlice_spec](Algebraic/Spill/Slice.lean) isolates a subroutine with $r$ registers and $w$-bit local addresses in $r+2^w$ cells. The six-register caller receives an absolute result pointer in register 3. For a subroutine costing $T$ instructions the call costs at most $10T+6$. [Record.Writer.fill and Record.Writer.copy](Record/Arrays.lean) append constant or resident arrays when building the input.

[Lowering](Program/Lowering.lean) replaces each instruction by a block and allows setup before each test. The simulation counts the final test of each loop and distinguishes rejection from a fault. [Spill.invoke](Algebraic/Spill/Invoke.lean) uses this to run a larger algebraic RAM routine on any six selected registers. For a source with r registers and width w, reserve r + 2ʷ cells. The first r cells hold its registers, followed by the source memory. Set the first two selected registers to the two base addresses. Every successful run takes at most ten times its original instruction count and the compiled code is at most ten times as long. [The regression](../Tests/Foundations/Spill.lean) exercises the last address of a relocated 88-register routine and checks the adjacent cells.

`Realizes p A B f T F` means that whenever the starting state represents an input `a` under `A`, the block `p` finishes in at most `T a` instructions. Its final state represents `f a` under `B`, and the two states satisfy `F`. A frame `Frame R W` allows changes to registers in `R` and memory addresses in `W`. All other locations must have their original values at exit.

```lean
import Computation.RAM.Composition
open RAMLib Cslib.GenericRAM

example {M : Model} {r : ℕ} {α β γ : Type} {p q : Code M r}
    {A : Rep M r α} {B : Rep M r β} {C : Rep M r γ}
    {f : α → β} {g : β → γ} {T : α → ℕ} {U : β → ℕ}
    {R S : Set (Fin r)} {W V : Set M.Address}
    (hp : Realizes p A B f T (Frame R W))
    (hq : Realizes q B C g U (Frame S V)) :
    Realizes (.seq p q) A C (g ∘ f) (fun a => T a + U (f a))
      (Frame (R ∪ S) (W ∪ V)) :=
  hp.compFrame hq
```

Both calls share the intermediate representation `B`. The second call runs on the exact state left by the first. If it needs a different layout, prove that the same cells satisfy that layout with `Realizes.view`, or include the code and time for a conversion.

| Proof task | Entry point |
| --- | --- |
| Prove a block with Frontier's weakest-precondition rules | [`Realizes.iff_wp`](RAM/Realization.lean) |
| Weaken a specification or increase its budget | [`Realizes.consequence`, `Realizes.mono`](RAM/Realization.lean) |
| Account for a register update, a store or a block without stores | [`Frame.set`, `Frame.write`, `Frame.of_no_store`](Memory/Frame.lean) |
| Infer an untouched register or a scratch set by `decide` | [`Frame.saved`, `Frame.registers`, `Frame.scratch`](Memory/Scratch.lean) |
| Restrict each store, including temporary writes | [`AtOps`, `WritesIn`](RAM/Access.lean) |
| Prove exact cost from a nonzero initial index | [`scanFromExact`](Algebraic/Scan.lean) |
| Prove time and store confinement with one invariant | [`scanWithWrites`](Algebraic/Scan.lean) |
| Replay after disturbing unread memory | [`Footprint.exists_of_exec`, `Footprint.replay_program`](Memory/Footprint.lean) |
| Initialize a scratch block and advance its pointer | [`alloc_spec`](Algebraic/Allocation.lean) |
| Combine arbitrary relations or collect changed locations | [`Realizes.comp`, `Realizes.compFrame`](RAM/Composition.lean) |
| Evaluate two functions on a shared input | [`Realizes.pair`](RAM/Composition.lean) |
| Choose a branch with path-specific costs | [`Realizes.branch`](RAM/Composition.lean) |
| Compose searches with a shared answer across widths | [`Realizes.solves`, `Solves.comp`](RAM/Composition.lean) |
| Turn width-by-width executions into a uniform search theorem | [`Solves.of_runs`](Algebraic/Width.lean) |
| Descend by a decreasing measure with a word guard | [`descend`](Algebraic/Scan.lean) |
| Export uniform search or function complexity including halt | [`Solves.work`, `Realizes.work`](Algebraic/Function.lean) |
| Return a register and charge the final halt | [`Realizes.executes`](RAM/Realization.lean) |
| Update field registers or multiply checked words | [Algebraic.Arithmetic](Algebraic/Arithmetic.lean) |
| Read or write a field array with checked addressing | [Algebraic.Array](Algebraic/Array.lean) |
| Scan a range with a fixed bound on the body cost | [`Algebraic.scan`](Algebraic/Scan.lean) |
| Sum variable body costs over the actual prefix values | [`Realizes.foldRange`](RAM/Loop.lean) |
| Prove early termination and an amortized bound | [`Realizes.loop`](RAM/Loop.lean) |
| Run a verified step k times with an indexed representation | [`Realizes.iterate`](Algebraic/Scan.lean) |
| Reuse a uniform time bound under equal encodings | [`Algebraic.view`](Algebraic/Function.lean) |
| Assemble a block returning a readable encoding | [`Realizes.executesSlice`](Algebraic/Function.lean) |

**Scope.** A representation is a predicate. An impossible input predicate makes a block contract vacuous, and an uninformative output predicate proves little. For a complete computation theorem, establish the input representation on actual encoded inputs and recover the mathematical answer from the output. `Realizes.executes` requires a represented state, valid control labels and a valid result register. It adds one instruction for halt. Frontier's function-level theorems also require encoding and word-width guarantees.

## Loops and time bounds

For tail recursion define a [Program.TailRec](../Foundations/Recursion/TailRec.lean) with a Boolean continuation test, a next state, a natural rank and a proof that the rank decreases on every taken step. `finish`, `stops` and `invariant` are purely mathematical. `total` sums any per-step charge on the nonterminal states. `amortized` telescopes the credits and keeps the final balance. [Realizes.tailRec](RAM/Recursion.lean) takes a guard proof and a framed body. It produces a fixed loop with cost `total (fun x => cost x + 2) a + 2`. Neither the rank nor a stopping index has to fit in a word. See the [stopping proof](../Applications/Cut/Uniform/LocalSearch/Theory/Minimum.lean) and [execution](../Applications/Cut/Uniform/LocalSearch/Work.lean) for one use. For recursion requiring a stack, storage and access to the stack still need an implementation.

For the [early-exit rule](RAM/Loop.lean), choose a mathematical state, a Boolean guard, a step and a final-result function. Show that taking a step preserves the final result, and at exit the state is the result. A natural potential must drop by at least the body cost plus two on every taken iteration. The conclusion charges the initial potential plus two for exit. The countdown at the end of [Tests.Foundations.Regression](../Tests/Foundations/Regression.lean) has potential 3n. The zero case executes no subtraction.

For a fold of length n, use `foldRange` when the cost depends on the prefix. Its bound sums the individual costs on the actual fold states, adds two per iteration, and pays two at exit. The [algebraic scan rules](Algebraic/Scan.lean) specialize this to checked word guards. The [recurrence lemma](RAM/Bounds.lean) accepts repeated subproblem sizes. Use `size_fits` for a single size, `word_capacity` for a bound of the form `2^b * (n+1)^d ≤ 2^w` and `fits_scaled` for a strict bound with an arbitrary multiplier. A full allocation may fill memory. Its one-past pointer then needs a separate check.

Use `workAt` when the time parameter differs from the extent needed for memory. For example, a sparse query may touch very few elements of a long vector. Time counts the actual reads. The whole encoding and any scratch space must fit at every allowed width.

## Rational inputs

[Agreement](Rational/Step.lean) relates each step of the ordered rational instance and the exact-real instance on embedded data, including faults. [Rational.slice_iff](Rational/Transfer.lean) preserves encoded outputs and exact times. Use `Rational.function` for functions or `Rational.specialize` for relational answers, proving both encoding equalities and the appropriate output property. To reuse a block inside a larger rational program, [Rational.reflectExec](Rational/Block.lean) also recovers its exit state. [Rational dot product](../Algorithms/Matrix/Rational/Dot.lean) illustrates both levels. A field instruction has unit cost in either model. [Algorithms.Matrix.DotProduct](../Algorithms/Matrix/DotProduct/README.md) studies separate tape bounds.

## Scratch space and replay

`alloc ptr len limit one value` reads a cursor, a length, the word one and an admissible fill value from registers. The first addition checks the new frontier. A store loop initializes every cell before use. It costs exactly 4n + 3 instructions, including the empty case. Only the cursor, limit and reserved interval may change. The length register can serve as the limit. A caller that needs the original base later must preserve it or charge for a copy.

`WritesIn k p s W` checks the destination of every store reachable from s. It follows Frontier's branch conditions and successful executions of earlier blocks. For loops, one induction over reachable loop heads suffices. The allocator and [matrix kernels](../Algorithms/Matrix/Operator/Basic.lean) prove this stronger property alongside their exit frames. A regression in [Tests.Foundations.Regression](../Tests/Foundations/Regression.lean) shows that a store of the previous value still requires write permission.

For a successful structured run of length n, `Footprint.exists_of_exec` gives read and write sets with combined cardinality at most n. A perturbation of initial memory disjoint from the read set gives another execution with the same registers and the same instruction count. The result concerns register values. For a returned pointer, use a slice proof to establish the contents as well.

### Returning one answer across widths

For a relation with multiple answers, `Solves` requires a single choice that works at every allowed width. With `Solves.of_runs`, prove existence of an admissible entry, uniqueness of the initial data across widths, and an execution returning some valid answer at each width. The rule takes the execution at the smallest allowed width. [Widening](Algebraic/Width.lean) preserves every successful operation, both test outcomes, the result slice and the exact instruction count. Failed operations give no such guarantee.

## Fair bit tapes

[Supply](Random/Sampling/Tape.lean) takes a WordRAM state with register 0 equal to zero and memory cell 0 holding n. The program initializes the remaining registers it needs, fills cells 1 through n with fair bits and halts within 6n + 7 instructions. It issues at most n queries, all to the fair-bit source. Each resulting word is literally 0 or 1, as in the algebraic RAM's length-prefixed Boolean list encoding.

[Block rejection](../Foundations/Probability/Rejection.lean) uses Frontier's `BlockRejectionSpec.decodeTrials`. For any fair tape of sufficient length, `mean_blocks` gives the exact sum of survival probabilities. `prefix_eq` only needs agreement through the last attempted block. A consumer may read a short prefix even if the supplier generated the full budget. The algebraic RAM accepts the bits as input. Running the WordRAM supplier is a separate cost.

[Adaptive trials](../Foundations/Probability/Conditional.lean) can retain state across calls. Use `amplify` with a predicate marking histories that still need a successful trial. On each reachable active history, prove that the chance of remaining active is at most p. On finished histories, use a pure identity step. The probability of still needing a success after k iterations is at most pᵏ. Reusing a past bit can invalidate this conditional bound.

[Tape.delivered](Random/Sampling/SharedTape.lean) exposes the final word buffer of a halted supplier after an immutable real-RAM prefix. Every cell, including the length, agrees with the Boolean encoding. The consumer in [Freivalds.Supply](../Algorithms/Matrix/Freivalds/Supply.lean) runs directly on that view. Its early stopping time changes the number of bits consumed. The producer still generates the full tape.

### Sampling a bounded index

The [capped sampler](Random/Sampling/Sampler.lean) takes n, an attempt limit k and a Boolean list of length at least kb, where b = ⌈log₂ n⌉. Each block is read most significant bit first. The first number below n wins. Exhaustion returns `none`. On a path using u blocks, [Sampler.exact](Random/Sampling/Sampler.lean) advances the cursor by ub bits and preserves all input cells. The [assembled program](Random/Sampling/Work.lean) takes exactly 18 + 4b + u(7b + 9) instructions through halt. Its time is O((k+1)(b+1)) with logarithmic words in n + k + the tape length + 1.

[Sampler.realization](Random/Sampling/Law.lean) connects all tapes in the support to that execution and identifies the law with Frontier's sequential sampler. For n > 0, failure has probability (1 − n/2ᵇ)ᵏ, at most 2⁻ᵏ. Each legal answer has the same probability. The expected read and instruction bounds are 2b and 36 + 18b. `Sampler.payoff` gives the exact signed expectation for any value assigned to the result and any linear charges on reads and time. [Examples](../Tests/Foundations/Sampling.lean) cover zero trials, a singleton, powers of two, early acceptance, rejection and exhaustion.

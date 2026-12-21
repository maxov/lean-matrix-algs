# RAMLib

RAMLib is a local Lean library for proving that a fixed [CSLib Frontier program](https://github.com/cslib-community/cslib-frontier/blob/552d1a36b4bb772c8cdf26274efcee06ea9d190d/CslibFrontier/Computability/GenericRAM/Structured.lean) implements an ordinary function within a given instruction budget. It builds independently of the matrix, graph and research libraries.

```sh
lake build RAMLib
lake env lean --run Replay.lean RAMLib
```

[Order](Algebraic/Order.lean) proves that `takeMin` and `takeMax` each cost two instructions over a linearly ordered field with a total comparison. The branch either copies the new value or jumps over the copy. Both paths preserve memory and all other registers. The same operations work for the rational model and Frontier’s exact-real RAM.

[`checkedDiv`](Algebraic/Arithmetic.lean) implements field division in four instructions, including the zero test. It returns zero and sets a field flag to one when the divisor is zero. Otherwise it performs the RAM division and clears the flag. The flag needs its own register. [Pointwise division](../MatrixAlgorithms/Pointwise.lean) uses the quotient on both paths.

[IntegerSearch](Algebraic/IntegerSearch.lean) computes the natural ceiling of a field element and the integer square root of a natural supplied in a field register. Choose seven distinct registers via an embedding `Fin 7 ↪ Fin r`. Slot 0 holds the input and slot 3 receives the result. Doubling and halving take logarithmic time in the result plus one and require no memory. The size of the result does not constrain the address width. The [checks](IntegerChecks.lean) include a square root of 1,000,000 under a six-bit word setting.

[Denominator.work](Algebraic/DenominatorWork.lean) recovers the reduced denominator from a single rational field cell. At each step the distance to the nearest integer preserves the denominator, and inversion of a nonzero distance reduces it by at least a factor of two. The accumulated product of these inverses gives the answer. For $b$ equal to the ceiling logarithm of the larger of the denominator and the rounded-up absolute input, the bound including halt is $26(b+1)^2$. This counts rational RAM instructions. It makes no claim about the bit cost of field arithmetic.

## Composing two implementations

[Registers.rename](GenericRAM/Registers.lean) embeds a routine in any injective selection of caller registers. The callee sees the same memory. `Registers.realizes` transports its contract and maps the register frame to those slots. `Registers.call` keeps every register outside the image unchanged. Renaming changes neither the program length nor the execution count. The [regression](Regression.lean) places a two-register routine in slots 1 and 3 of a four-register caller.

`Realizes p A B f T F` means that whenever the starting state represents an input `a` under `A`, the block `p` finishes in at most `T a` instructions. Its final state represents `f a` under `B`, and the two states satisfy `F`. A frame `Frame R W` allows changes to registers in `R` and memory addresses in `W`. All other locations must have their original values at exit.

```lean
import RAMLib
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

The [exact-real example](Regression.lean) proves separate contracts for negation and storage, then combines them. It also checks that Lean rejects incompatible calls, an understated bound, an incorrect preservation claim and a missing address precondition.

| Proof task | Entry point |
| --- | --- |
| Prove a block with Frontier's weakest-precondition rules | [`Realizes.iff_wp`](GenericRAM/Realization.lean) |
| Weaken a specification or increase its budget | [`Realizes.consequence`, `Realizes.mono`](GenericRAM/Realization.lean) |
| Account for a register update, a store or a block without stores | [`Frame.set`, `Frame.write`, `Frame.of_no_store`](GenericRAM/Frame.lean) |
| Infer an untouched register from the program | [`Frame.reg_of_untouched`](GenericRAM/Frame.lean) |
| Restrict each store, including temporary writes | [`AtOps`, `WritesIn`](GenericRAM/Access.lean) |
| Prove exact cost from a nonzero initial index | [`scanFromExact`](Algebraic/Scan.lean) |
| Prove time and store confinement with one invariant | [`scanWithWrites`](Algebraic/Scan.lean) |
| Replay after disturbing unread memory | [`Footprint.exists_of_exec`, `Footprint.replay_program`](GenericRAM/Footprint.lean) |
| Initialize a scratch block and advance its pointer | [`alloc_spec`](Algebraic/Allocation.lean) |
| Combine arbitrary relations or collect changed locations | [`Realizes.comp`, `Realizes.compFrame`](GenericRAM/Composition.lean) |
| Evaluate two functions on a shared input | [`Realizes.pair`](GenericRAM/Composition.lean) |
| Choose a branch with path-specific costs | [`Realizes.branch`](GenericRAM/Composition.lean) |
| Compose searches with a shared answer across widths | [`Realizes.solves`, `Solves.comp`](GenericRAM/Composition.lean) |
| Turn width-by-width executions into a uniform search theorem | [`Solves.of_runs`](Algebraic/Width.lean) |
| Descend by a decreasing measure with a word guard | [`descend`](Algebraic/Scan.lean) |
| Export uniform search or function complexity including halt | [`Solves.work`, `Realizes.work`](Algebraic/Function.lean) |
| Return a register and charge the final halt | [`Realizes.executes`](GenericRAM/Realization.lean) |
| Update field registers or multiply checked words | [Arithmetic](Algebraic/Arithmetic.lean) |
| Read or write a field array with checked addressing | [Array](Algebraic/Array.lean) |
| Scan a range with a fixed bound on the body cost | [`Algebraic.scan`](Algebraic/Scan.lean) |
| Sum variable body costs over the actual prefix values | [`Realizes.foldRange`](GenericRAM/Loop.lean) |
| Prove early termination and an amortized bound | [`Realizes.loop`](GenericRAM/Loop.lean) |
| Run a verified step k times with an indexed representation | [`Realizes.iterate`](Algebraic/Scan.lean) |
| Reuse a uniform time bound under equal encodings | [`Algebraic.view`](Algebraic/Function.lean) |
| Assemble a block returning a readable encoding | [`Realizes.executesSlice`](Algebraic/Function.lean) |

**Scope.** A representation is a predicate. An impossible input predicate makes a block contract vacuous, and an uninformative output predicate proves little. For a complete computation theorem, establish the input representation on actual encoded inputs and recover the mathematical answer from the output. `Realizes.executes` requires a represented state, valid control labels and a valid result register. It adds one instruction for halt. Frontier's function-level theorems also require encoding and word-width guarantees.

## A complete scalar computation

The [graph energy proof](../GraphAlgorithms/Energy.lean) uses `compFrame` twice. Setup costs 8 instructions, the scan costs at most `m * (15 + 2) + 2`, and writing the scalar at address zero takes one more. The block contract `GraphAlgorithms.energy_spec` therefore bounds the total by `17m + 11` and preserves every other memory cell. `energy_time` adds the halt, and `energy_work` exports the result as Frontier's `RealComputableInO`.

## Migration plan

| Stage | Deliverable |
| --- | --- |
| 1. Generic contracts (implemented) | Compose blocks with instruction bounds and preservation proofs. Check an assembled program on the exact-real RAM. |
| 2. Algebraic RAM (implemented) | Reuse Frontier's checked array operations and loop rules. Prove reusable arithmetic and scan lemmas, then recover the existing [graph energy bound](../GraphAlgorithms/Energy.lean) of 17m + 12. |
| 3. Vector kernels (implemented) | [MatrixAlgorithms](../MatrixAlgorithms/README.md) verifies addition, scaling and dot products, including empty inputs, and exports Frontier complexity theorems. |
| 4. Dense matrices (implemented) | [Rectangular matrix-vector multiplication](../MatrixAlgorithms/DenseWork.lean) reuses the read-only dot product and proves the scratch requirement. |
| 5. Iterative algorithms (implemented) | [Richardson iteration](../MatrixAlgorithms/RichardsonWork.lean) composes the kernels and charges setup, scratch access, repeated steps and loop overhead. |
| 6. Graph applications (implemented) | [GraphAlgorithms](../GraphAlgorithms/README.md) verifies energy, cut capacity and full cut scores. Uniform and nonuniform cut proofs reuse the programs. The two machine models share the mathematical inputs and Richardson convergence theorem. |

`RAMLib`, `MatrixAlgorithms` and `GraphAlgorithms` have no dependency on the banked machine. Existing proofs with distinct cost, storage, tape or bit guarantees live under [MatrixAlgorithms.Banked](../MatrixAlgorithms/Banked.lean), [GraphAlgorithms.Banked](../GraphAlgorithms/Banked.lean) and [RealRAM](../RealRAM.lean). See the [model boundaries](../DESIGN.md) for how those guarantees differ.

## Scratch space and replay

`alloc ptr len limit one value` reads a cursor, a length, the word one and an admissible fill value from registers. The first addition checks the new frontier. A store loop initializes every cell before use. It costs exactly 4n + 3 instructions, including the empty case. Only the cursor, limit and reserved interval may change. The length register can serve as the limit. A caller that needs the original base later must preserve it or charge for a copy.

`WritesIn k p s W` checks the destination of every store reachable from s. It follows Frontier's branch conditions and successful executions of earlier blocks. For loops, one induction over reachable loop heads suffices. The allocator and [matrix kernels](../MatrixAlgorithms/Operator.lean) prove this stronger property alongside their exit frames. A regression in [Regression.lean](Regression.lean) shows that a store of the previous value still requires write permission.

For a successful structured run of length n, `Footprint.exists_of_exec` gives read and write sets with combined cardinality at most n. A perturbation of initial memory disjoint from the read set gives another execution with the same registers and the same instruction count. The result concerns register values. For a returned pointer, use a slice proof to establish the contents as well.

### Returning one answer across widths

For a relation with multiple answers, `Solves` requires a single choice that works at every allowed width. With `Solves.of_runs`, prove existence of an admissible entry, uniqueness of the initial data across widths, and an execution returning some valid answer at each width. The rule takes the execution at the smallest allowed width. [Widening](Algebraic/Width.lean) preserves every successful operation, both test outcomes, the result slice and the exact instruction count. Failed operations give no such guarantee.

## Fair bit tapes

[Supply](Tape.lean) takes a WordRAM state with register 0 equal to zero and memory cell 0 holding n. The program initializes the remaining registers it needs, fills cells 1 through n with fair bits and halts within 6n + 7 instructions. It issues at most n queries, all to the fair-bit source. Each resulting word is literally 0 or 1, as in the algebraic RAM's length-prefixed Boolean list encoding.

[Block rejection](Rejection.lean) uses Frontier's `BlockRejectionSpec.decodeTrials`. For any fair tape of sufficient length, `mean_blocks` gives the exact sum of survival probabilities. `prefix_eq` only needs agreement through the last attempted block. A consumer may read a short prefix even if the supplier generated the full budget. The algebraic RAM accepts the bits as input. Running the WordRAM supplier is a separate cost.

[Adaptive trials](Random.lean) can retain state across calls. Use `amplify` with a predicate marking histories that still need a successful trial. On each reachable active history, prove that the chance of remaining active is at most p. On finished histories, use a pure identity step. The probability of still needing a success after k iterations is at most pᵏ. Reusing a past bit can invalidate this conditional bound.

### Sampling a bounded index

The [capped sampler](Algebraic/Sampler.lean) takes n, an attempt limit k and a Boolean list of length at least kb, where b = ⌈log₂ n⌉. Each block is read most significant bit first. The first number below n wins. Exhaustion returns `none`. On a path using u blocks, [Sampler.exact](Algebraic/Sampler.lean) advances the cursor by ub bits and preserves all input cells. The [assembled program](Algebraic/SamplerWork.lean) takes exactly 18 + 4b + u(7b + 9) instructions through halt. Its time is O((k+1)(b+1)) with logarithmic words in n + k + the tape length + 1.

[Sampler.realization](Algebraic/SamplerLaw.lean) connects all tapes in the support to that execution and identifies the law with Frontier's sequential sampler. For n > 0, failure has probability (1 − n/2ᵇ)ᵏ, at most 2⁻ᵏ. Each legal answer has the same probability. The expected read and instruction bounds are 2b and 36 + 18b. `Sampler.payoff` gives the exact signed expectation for any value assigned to the result and any linear charges on reads and time. [Examples](SamplerChecks.lean) cover zero trials, a singleton, powers of two, early acceptance, rejection and exhaustion.

# RealRAM Phase 2

Use `import RealRAM.PhaseTwo` for the client proofs, compilers, and regressions.
The main `RealRAM` import includes this module. Names below are relative to
`RealRAM`. The structured [instruction charges](MODEL.md) are unchanged.

## Results by milestone

| Milestone | Entry points | Source and target | Quantified inputs and guarantees |
|---|---|---|---|
| E | [`Reusable.repeated`](RealRAM/Reusable.lean), [`Code.reads_sound`](RealRAM/ReadFootprint.lean), [`Operator.twoQueries`](MatrixAlgorithms/OperatorCall.lean) | Service contract to structured RAM | Every valid datum and history covered by the invariant. Pay setup, count evaluation plus one, then generation, moves, query and two control steps per call. Direct operators start ready. On Frontier, two square applications pay eight argument moves and one copy with setup at 7n + 6. |
| F | [`Realization.comp`](RealRAM/Realization.lean), [`Shared.both`](MatrixAlgorithms/Banked/Shared.lean), [`Shared.once`](MatrixAlgorithms/Banked/CallTrace.lean) | Direct composition of certified calls | Every matching memory for a linked operator with r rows. Both placements cost at most M + (6 + 12r) + (3 + 9r). Only one product appears in the measured trace. |
| G | [`Vector`](MatrixAlgorithms/VectorCompose.lean), [`Body`](MatrixAlgorithms/Banked/Combinators.lean), [`Indexed`](MatrixAlgorithms/IndexedWork.lean) | Functional specifications to core RAM witnesses | The Frontier budgets for addition, dot and x + 2y are 10n + 9, 9n + 11 and 20n + 12, including halt. Frontier gather and additive scatter cost at most 9m + 10 and 11m + 12 including halt over m valid indices, including duplicates. |
| H | [`Clients.solver_time`](MatrixAlgorithms/Banked/Clients.lean), [`Richardson.approximation`](MatrixAlgorithms/Banked/RichardsonProof.lean) | Richardson recurrence to core RAM | All compatible square direct operators and runtime n, k. Budget 3 + k(MA + MB + 21n + 8) given per-step envelopes. Convergence also needs a solution and contraction. Dense and COO bounds below require neither. |
| I1 | [`Random.RandomCode.execute`](RealRAM/RandomCode.lean), [`Random.Tree.padded`](RealRAM/RandomTree.lean) | Either deterministic mode to random tape and finite law | Every tape and starting cursor. Embedding costs no draws. A draw pays address evaluation plus two. A leaf at depth d has mass 2⁻ᵈ. |
| I2 | [`Random.joint`](RealRAM/RandomCode.lean), [`Random.Tree.amplify`](RealRAM/Amplification.lean), [`conditional_union`](RealRAM/RandomChecks.lean) | Path contracts to probability bounds | Success at least s and time tail at most q give joint probability at least s − q. A conditional bound p on each reachable history gives pᵏ for all failures. |
| I3 | [`Random.Sample.algorithm`](RealRAM/Sampler.lean), [`Freivalds.sound`](MatrixAlgorithms/Banked/Freivalds.lean), [`Freivalds.time`](RealRAM/RandomChecks.lean) | Core RAM with independent fair draws | Sampler for n ≥ 1 and k attempts, b = ⌈log₂ n⌉, costs at most kb draws and 33 + 22b + k(14 + 18b) steps. Dense product test for n ≥ 0 costs at most kn draws and 60(1 + k(n² + n + 1)) steps. |
| J1 | [`Flat.linear`, `Flat.algorithm`](RealRAM/FlatTransfer.lean), [`Flat.everyTape`](RealRAM/FlatSampler.lean), [`Flat.sampler_finite`](RealRAM/RandomChecks.lean) | Both modes to bounded unsigned words and exact real cells | One translation per source program. At most 3T + 1 steps including halt if text length and source natural peak fit. The sampler uses one width chosen for all tapes. |
| J2 | [`Rational.agreement`](RealRAM/RationalRAM.lean), [`Rational.Fraction`](RealRAM/Fraction.lean) | Rational structured RAM to real structured RAM | Every rational memory, program, and environment in either mode. Equal decisions, steps and natural peak. Unreduced b- and c-bit components need b+c bits for products, division and cross products, b+c+1 for sums. |
| J3 | [`Wire.transfer`, `Wire.priced`](RealRAM/WireBound.lean), [`Wire.twoMachines`](MatrixAlgorithms/Banked/WireDot.lean), [`Bit.tapeDot`](RealRAM/BitTape.lean) | Deterministic rational core to three binary tapes. Separate paired input to a streaming machine | Every finite table of naturals and rational triples. The general budget is computed by `Wire.limit` and includes dictionary scans. For integer magnitudes below 2ᵇ the streaming bound is 146(n+1)(b+⌈log₂(n+2)⌉)² tape ticks. |

## From the recurrence to RAM

The [recurrence](MatrixAlgorithms/Banked/Richardson.lean) iterates
`fun v => v + η • B (b - A v)` exactly k times on the initial vector.
`Richardson.System` links actions to two implementations and proves that their
raw inputs can coexist. Matrix values, dimensions, right side, initial iterate,
step size, and iteration count are runtime data.

```lean
import RealRAM.PhaseTwo
open RealRAM Richardson
noncomputable section

def mySolver {F G : Family} (S : System F G) :
    Realization (inputs S) outputs (GraphOf (solve S)) false :=
  construct S

#check (mySolver denseSystem).impl.correct
#check (mySolver sparseSystem).impl.computable
#check Clients.solver_time
#check Clients.dense_bound
#check Clients.sparse_bound
#check Richardson.counts denseSystem
#check Richardson.exactBudget denseSystem
end
```

1. `Richardson.construct` selects the proved implementation directly.
   Each [realization](RealRAM/Realization.lean) packages a program with
   its cost function, write region and correctness proof.
2. `Richardson.constructAt` uses `Realization.iterate`. The default placement
   uses bank 3 for both the image and the residual, and 4 for the correction.
   Subtraction safely overwrites the image after reading its current cell.
   The alternate placement puts the residual in 7. Both keep the iterate in
   bank 1 and use it as the output, so there is no parity-dependent copy.
   The allocator checks these particular live ranges. A new schedule needs
   its own placement proof.
3. `Richardson.emitted` identifies the loop. `Richardson.counts` checks the
   erased execution and exactly k calls each to A and B. `exactBudget`
   sums the actual trajectory's declared query bounds. These bounds may
   exceed measured runtime. Each subtraction costs 3 + 9n and each update
   3 + 12n, plus two loop steps. `envelope` replaces query prices by
   uniform bounds.
4. With a supplied diagonal B, `Clients.dense_bound` and
   `Clients.sparse_bound` use constant 40 times (k+1)(n²+n+1) and
   (k+1)(m+n+1), respectively. COO entries may repeat. Direct setup is
   `skip`. The [Frontier reciprocal program](MatrixAlgorithms/Reciprocal.lean) costs 12n + 7 including halt and guards zero denominators.
5. `Richardson.convergence` uses the Euclidean norm √⟪v,v⟫. Given A x★ = b
   and contraction factor 0 ≤ ρ < 1, the error is at most ρᵏ times the
   initial error. The solution is quantified in the proof. `diagonalHalf`
   checks ρ = 1/2 for a positive diagonal, supplied reciprocal and η = 1/2.

## Randomness and words

The bounded sampler computes b by doubling. A status cell distinguishes
exhaustion from a valid zero. Failure has mass (1 − n/2ᵇ)ᵏ ≤ 2⁻ᵏ.
Conditional on positive success probability the result is uniform. Expected
cost is at most 2b draws and 73 + 58b steps. For n = 3, k = 2, each legal
value has mass 5/16 and failure has mass 1/16. `Random.Tree.no_third`
rules out infallible uniform thirds with bounded fair bits.

Freivalds generates a fresh Boolean vector in each executed trial and uses
three dense products. An equal product always passes. A false product passes
with probability at most 2⁻ᵏ. Zero trials accept in six steps.
`Freivalds.measured` and `sound` give separate path and probability
theorems. The sampler also supplies a `RandomizedAlgorithm` record with peak,
frame, expectations and a cap-based tail bound.

[Flat instructions](RealRAM/Flat.lean) each cost one step. These include
literals, lexical indices, zero, one, word-to-real cast, natural and real
loads and stores, arithmetic, comparisons, draw, enter, advance, leave,
flag reset, early stop, conditional and unconditional jumps and halt.
Frontier supplies the assembler and counts the jumps for each control path.
Extended mode includes natural quotient and remainder, and real min and max.
The target uses the source's total division and truncated subtraction.
A checked operation can fault. The PC and both address components must fit.
Instruction literals live in the fixed program and are checked when used.
[Register storage](RealRAM/FlatBalance.lean) is bounded by text length plus
the condition flag. The read-only tape cursor is external accounting.

`Flat.Represents` uses a source completion. `pack` retains the addressable
region and reduces naturals modulo 2ʷ. Peak safety keeps every accessed
value exact. Include exposed layout extents and required contents in B
when reading the result. With D = text length + 1, D(B+1) < 2ʷ suffices.
`Flat.wordWidth` gives a logarithmic choice for polynomial B+1.
[The bilinear programs](MatrixAlgorithms/Bilinear.lean)
now run directly on the algebraic RAM. They need space for the encoded input and
the product buffer, including one cell for a scalar on an empty product.
[Richardson.denseFlat and Richardson.sparseFlat](MatrixAlgorithms/Banked/RichardsonFlat.lean)
transfer the same solver. Include k and the runtime parameter bank
6 in the maximum along with the corresponding [square matrix peak](MatrixAlgorithms/Banked/FlatBilinear.lean). Both
results pay at most three times the structured budget plus one.

## From signed vectors to tape ticks

```lean
import RealRAM.PhaseTwo
open RealRAM
#check IntegerDot.partialSum
#check Wire.compiledDot
#check Bit.tapeDot
#check Wire.twoMachines
#check Wire.cancel
#check Wire.fractionRun
```

For x = [2, −2] and y = [−3, −3], choose b = 2. The two products are
−6 and 6. `IntegerDot.partialSum` bounds every subset sum in sign-magnitude
by 2b + ⌈log₂(n+1)⌉ + 2 bits. The two machines have different input formats.

* **Generic compiler.** `Wire.dotInput` stores n at natural address (0,0)
  and the integer vectors at scalar banks 1 and 2. Encode a natural a by writing the bit 1
  a times followed by the bit 0, so zero occupies one symbol. A rational triple
  ((p,m),d) denotes (p−m)/(d+1). Thus −2 uses ((0,2),0). A pair concatenates
  codes. A list prefixes each record with one and terminates with zero.
  Missing cells read zero. Writes prepend records and the most recent wins.
  `Wire.genericDot` compiles the existing inner product and performs one
  last dictionary lookup for (4,0). The output is a rational triple.
* **Streaming machine.** `Bit.stream` reads the pair of signs, first
  magnitude most significant digit first, separator, second magnitude,
  separator, then the next pair. Blank ends the input. Seven stacks hold
  input, operands, positive and negative totals, and two rewind buffers.
  `Bit.multiply` implements binary shift and add. The output is two
  little-endian magnitudes interpreted by subtraction. `Bit.paired`
  proves a 73(n+1)(b+⌈log₂(n+2)⌉)² transition bound. Two synchronous
  tape ticks suffice for each transition, including rewinds.

[The general backend](RealRAM/WireCompiler.lean) accepts every deterministic
core program. Scope and loop state travel on the data tape. Two scratch tapes
start blank and are emptied between routing operations. [The target](RealRAM/WireTape.lean)
uses finite sequences, branch and loop back edges. Each local transition
takes two ticks, reads only head symbols and moves a head by at most one
cell per tick. Input and output are already encoded at the interface.
No preprocessing pass or runtime size advice is assumed.

`Wire.Certificate` gives a concrete run and a scan log. If instruction j
scans rⱼ bits, charge 2(3rⱼ+1) ticks, including transfer and rewinding.
A push or control test has rⱼ = 0. Summing over the H executed stack
instructions counts address traversal, memory, control and arithmetic.
For S initial records with natural fields below 2ʷ and rational components
below 2ᵇ, let L = S(3·2ʷ + 3·2ᵇ + 1) + 2. `Wire.priced` gives the
loose bound (L+1)10ᴴ and the independent static bound `limit code L`.
H counts stack instructions including unary arithmetic loops.
[The static recurrence](RealRAM/WirePrice.lean) threads a bound on work
plus live data through sequence and branch, and iterates the body envelope
at most once per incoming symbol. `Wire.dotBudget n b` uses S = 1+2n
and w = ⌈log₂(n+4)⌉. This general bound can be extremely large.
Only the binary streaming implementation has the quadratic width bound.

`Wire.fractionRun` exercises division of 2/3 by 5/7 and a branch on the
result being below one. It checks the actual denominator 15, value 14/15
and branch flag. The separate `Rational.Fraction` API uses signed numerators
and positive denominators with every 0/d representing zero. Neither
representation assumes free reduction. `growth_bits` checks that k squarings
from two yield a numerator with 2ᵏ+1 bits.

## Verification

```sh
lake build
lake env lean MatrixAlgorithms/Banked/Regression.lean
lake env lean RealRAM/PhaseTwo.lean
lake env lean --run PhaseTwoSmoke.lean
lake env lean Audit.lean
lake env lean --run Replay.lean RealRAM
```

The project audit checks source coverage and transitive axiom dependencies.
[PhaseTwo](RealRAM/PhaseTwo.lean) refutes an undercharged addition using its
exact run and checks the solver, random sampler and arithmetic edge cases.

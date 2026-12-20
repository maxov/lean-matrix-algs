# RealRAM Phase 2

Use `import MatrixAlgorithms` for the Frontier solvers and `import RealRAM.PhaseTwo` for the remaining compilers and regressions.
The main `RealRAM` import includes this module. Names below are relative to
`RealRAM`. The structured [instruction charges](MODEL.md) are unchanged.

## Results by milestone

| Milestone | Entry points | Source and target | Quantified inputs and guarantees |
|---|---|---|---|
| E | [`Reusable.repeated`](RealRAM/Reusable.lean), [`Code.reads_sound`](RealRAM/ReadFootprint.lean), [`Operator.twoQueries`](MatrixAlgorithms/OperatorCall.lean) | Service contract to structured RAM | Every valid datum and history covered by the invariant. Pay setup, count evaluation plus one, then generation, moves, query and two control steps per call. Direct operators start ready. On Frontier, two square applications pay eight argument moves and one copy with setup at 7n + 6. |
| F | [`Shared.once`, `Shared.verified`](MatrixAlgorithms/Shared.lean) | One Frontier product, followed by norm and addition | The two placements cost M + 17r + 31 including halt. The execution splits at the one call site. Only the output and scratch ranges can change. |
| G | [`Vector`](MatrixAlgorithms/VectorCompose.lean), [`Vector.fold_work`](MatrixAlgorithms/Fold.lean), [`Indexed`](MatrixAlgorithms/IndexedWork.lean) | Functional specifications to Frontier | The Frontier budgets for addition, dot and x + 2y are 10n + 9, 9n + 11 and 20n + 12, including halt. Frontier gather and additive scatter cost at most 9m + 10 and 11m + 12 including halt over m valid indices, including duplicates. |
| H | [`Preconditioned.program_spec`](MatrixAlgorithms/PreconditionedLoop.lean), [`solve_approx`](MatrixAlgorithms/PreconditionedWork.lean) | Richardson recurrence to Frontier | All compatible square direct operators and runtime n, k. Budget 23 + k(MA + MB + 21n + 23) given per-step envelopes. Convergence also needs a solution and contraction. |
| I1 | [Tape.supply](RAMLib/Tape.lean), [Tape.prefix_eq](RAMLib/Rejection.lean) | Frontier randomized WordRAM and supplied bits | At most 6N + 7 instructions through halt to supply N fair bits. A fixed prefix of d bits has mass 2⁻ᵈ on every padded tape. |
| I2 | [`RAMLib.Random.joint`, `amplify`, `conditional_union`](RAMLib/Random.lean) | Frontier probabilistic computations | Success at least s and time tail at most q give joint probability at least s − q. A conditional bound p on each reachable history gives pᵏ for all failures. |
| I3 | [Sampler.realization](RAMLib/Algebraic/SamplerLaw.lean), [Freivalds.realization](MatrixAlgorithms/FreivaldsLaw.lean) | Exact-real RAM on supplied fair bits | The sampler uses at most kb reads and 18 + 4b + k(7b + 9) instructions. The dense product test for n ≥ 0 costs at most kn reads and 20 + k(27n² + 51n + 53) steps. |
| J1 | [`Flat.linear`, `Flat.algorithm`](RealRAM/FlatTransfer.lean) | Both modes to bounded unsigned words and exact real cells | One translation per source program. At most 3T + 1 steps including halt if text length and source natural peak fit. |
| J2 | [`Rational.agreement`](RealRAM/RationalRAM.lean), [`Rational.Fraction`](RealRAM/Fraction.lean) | Rational structured RAM to real structured RAM | Every rational memory, program, and environment in either mode. Equal decisions, steps and natural peak. Unreduced b- and c-bit components need b+c bits for products, division and cross products, b+c+1 for sums. |
| J3 | [`Wire.transfer`, `Wire.priced`](RealRAM/WireBound.lean), [`Wire.twoMachines`](MatrixAlgorithms/Banked/WireDot.lean), [`Bit.tapeDot`](RealRAM/BitTape.lean) | Deterministic rational core to three binary tapes. Separate paired input to a streaming machine | Every finite table of naturals and rational triples. The general budget is computed by `Wire.limit` and includes dictionary scans. For integer magnitudes below 2ᵇ the streaming bound is 146(n+1)(b+⌈log₂(n+2)⌉)² tape ticks. |

## From the recurrence to RAM

The [recurrence](MatrixAlgorithms/Convergence.lean) iterates
`fun v => v + η • B (b - A v)` exactly k times on the initial vector.
The matrix entries, dimensions, right side, initial iterate, step size and
iteration count come from the [input](MatrixAlgorithms/PreconditionedInput.lean).
For example, specialize the same program to dense and coordinate-list inputs
with a supplied diagonal preconditioner.

```lean
import MatrixAlgorithms
open MatrixAlgorithms Operator Preconditioned

#check Preconditioned.program rows diagonal true
#check Preconditioned.program triples diagonal false
#check Preconditioned.program_spec
#check Preconditioned.envelope
#check Preconditioned.solve_approx
#check Preconditioned.dense_bound
#check Preconditioned.sparse_bound
```

1. Use `true` to reuse the image buffer for the residual. Use `false` to
   store them separately. Both placements put the final iterate in the
   initial vector's cells. The right side and both operators survive.
2. [The loop](MatrixAlgorithms/PreconditionedLoop.lean) records the two calls
   in each step, with their actual arguments. Their declared prices may be
   larger than the executed time. Add 21n + 23 for update and control and
   pay 23 once for setup, exit and halt.
3. [The concrete bounds](MatrixAlgorithms/Preconditioners.lean) give a
   constant of 42 times (k+1)(n²+n+1) or (k+1)(z+n+1) for z stored entries.
   COO entries may repeat. The [reciprocal program](MatrixAlgorithms/Reciprocal.lean)
   costs 12n + 7 including halt and guards zero denominators. Computing the
   supplied diagonal is a separate operation.
4. Given A x★ = b and contraction factor 0 ≤ ρ < 1, `solve_approx` bounds
   the Euclidean error by ρᵏ times the initial error. `diagonalHalf`
   checks ρ = 1/2 for a positive diagonal, supplied reciprocal and η = 1/2.

## Randomness and words

[Bounded rejection](RAMLib/Algebraic/Sampler.lean) computes b = ⌈log₂ n⌉ by
doubling. A status word distinguishes exhaustion from a valid zero.
For positive n, failure has mass (1 − n/2ᵇ)ᵏ ≤ 2⁻ᵏ. Conditional on positive
success probability the result is uniform. The expected cost is at most
2b bit reads and 36 + 18b instructions including halt. With n = 3 and
k = 2, [Lean checks](RAMLib/SamplerChecks.lean) that each legal value
has mass 5/16 and failure has mass 1/16. [Tape.no_third](RAMLib/Tape.lean)
rules out infallible uniform thirds with bounded fair bits.

[Freivalds](MatrixAlgorithms/FreivaldsWork.lean) reads a fresh Boolean vector in
each executed trial and uses three dense products. Equal products pass on
every tape. A false product passes with probability at most 2⁻ᵏ. Zero trials
accept in 20 steps. The [cost proof](MatrixAlgorithms/FreivaldsLaw.lean)
also bounds the expected reads by 2n for a false product.

[Flat instructions](RealRAM/Flat.lean) each cost one step. These include
literals, lexical indices, zero, one, word-to-real cast, natural and real
loads and stores, arithmetic, comparisons, enter, advance, leave,
flag reset, early stop, conditional and unconditional jumps and halt.
Frontier supplies the assembler and counts the jumps for each control path.
Extended mode includes natural quotient and remainder, and real min and max.
The target uses the source's total division and truncated subtraction.
A checked operation can fault. The PC and both address components must fit.
Instruction literals live in the fixed program and are checked when used.
[Register storage](RealRAM/FlatBalance.lean) is bounded by text length plus
the condition flag.

`Flat.Represents` uses a source completion. `pack` retains the addressable
region and reduces naturals modulo 2ʷ. Peak safety keeps every accessed
value exact. Include exposed layout extents and required contents in B
when reading the result. With D = text length + 1, D(B+1) < 2ʷ suffices.
`Flat.wordWidth` gives a logarithmic choice for polynomial B+1.
[The bilinear programs](MatrixAlgorithms/Bilinear.lean)
now run directly on the algebraic RAM. They need space for the encoded input and
the product buffer, including one cell for a scalar on an empty product.
The [preconditioned solver](MatrixAlgorithms/Preconditioners.lean) also runs
directly on Frontier. The room bounds include both operator slices and
all scratch. The encoded count k must fit in a word.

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
[Vector checks](MatrixAlgorithms/VectorChecks.lean) rule out undercharging.
[Solver checks](MatrixAlgorithms/PreconditionedChecks.lean) exercise both
scratch placements. [Sampler checks](RAMLib/SamplerChecks.lean) and [Freivalds checks](MatrixAlgorithms/FreivaldsChecks.lean) cover early exits. [PhaseTwo](RealRAM/PhaseTwo.lean) checks arithmetic edge cases.

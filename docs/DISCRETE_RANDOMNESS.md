# Discrete randomness verification

This guide covers the finite grid implementation. The [exact adaptive solver](EXACT_RANDOMNESS.md) draws additional digits when a boundary remains unresolved and computes the parameter header on the RAM.

The framework gives adaptive algorithms a common interface for independent
words and fair bits. It counts the work of both the random source and the
exact-real arithmetic program that consumes its output. A failed or
exhausted run counts against the failure budget.

## Checklist

- [x] Prove finite sampling bounds for arbitrary bounded continuation tests.
- [x] Prove the adaptive RAM composition rules.
- [x] Prove the exact uniform and weighted laws, stopping and finite bit budgets.
- [x] Verify word and bit sources and their common RAM interface.
- [x] Demonstrate reuse in an independent randomized algorithm.
- [x] Transfer the joint elimination guarantee to discrete randomness.
- [x] Verify construction and refinement from graph, demand and discrete source.
- [x] Derive expected and high-probability time, space and randomness bounds.
- [x] Add regression proofs, export public APIs and update guides.
- [x] Run the full build, declaration audit and kernel replay.

At code commit `3a6f2b7`, `bash scripts/verify.sh` passed all 9,583 build
jobs, the audit of 26,328 declarations, both Frontier checks and kernel
replay of all nine libraries. The updated guides passed checks for
10 snippets, 125 focused imports and 11 public roots.

## Sampling mathematics

Use [Weighted](../Algorithms/Foundations/Probability/Weighted.lean)
for uniform and nonnegative weighted choices with positive total mass.
For a partition of the unit interval into d bins, each b-bit prefix
represents a cell of width 2⁻ᵇ. A sample is certified once the entire
cell lies in a bin. Every longer prefix returns the same answer.

- [Dyadic](../Algorithms/Foundations/Probability/Dyadic.lean) proves
  convergence to the exact law and exhaustion probability at most 2d/2ᵇ.
- [Consumption](../Algorithms/Foundations/Probability/Consumption.lean)
  proves the sampler needs at most ⌈log₂ d⌉ + 4 bits in expectation at any cap.
- [Transfer](../Algorithms/Foundations/Probability/Transfer.lean)
  bounds the effect of finite resolution on a bounded continuation,
  including batches of independent choices.
- [Tests](../Tests/Foundations/Discrete.lean) check probability
  1/3, an impossible zero-weight outcome and an ambiguous two-bit cell.

## Elimination with a finite source

[Discrete.trial](../Algorithms/Laplacian/Elimination/Theory/Incidence/Discrete/Trial.lean)
bounds the joint probability of excessive draws, excessive scans or
spectral failure by 4/k. The discrete program uses left endpoints of
uniform grid cells. The proof charges at most 1/k for the change of
law across all adaptive decisions, in addition to 3/k for elimination.
In particular this argument does not require a bound on weight ratios.

The [stream rules](../Algorithms/Foundations/Probability/Stream.lean)
split off fresh blocks and discard unused suffixes. The proof examines
a full worst-case stream. Only the first n+1 pivot slots and two words
per budgeted draw are needed for the guarantee. The draw cursor, scans
and error refer to the same elimination trajectory.

## Packed Frontier sources

[Words.supply](../Algorithms/Machine/Randomness/Sampling/Words/Supply.lean) proves a uniform law
on the complete function space of n words of b bits. Both flat WordRAM
programs use 11 registers and write n words in a shared buffer. They
include the final halt in their time budgets.

| Source | Query bound | Allowed query | Instruction budget |
|---|---|---|---|
| `.word` | n | Uniform from 0 through 2ᵇ−1 | 6n+3 |
| `.bit` | bn | Uniform from 0 through 1 | (6b+9)n+3 |

[Words.payoff](../Algorithms/Machine/Randomness/Sampling/Words/Shared.lean) transfers an arbitrary
real payoff to the actual program. [Freivalds.discrete](../Algorithms/Matrix/Freivalds/Discrete.lean)
uses the shared buffer for matrix-product verification, including early
termination, both halts and the 2⁻ᵏ false-positive bound.

## Conversion to bucket inputs

[Decode](../Algorithms/Laplacian/Variants/Grid/Decode.lean) reuses the
uninitialized vertex pool for the source buffer. Five strided passes
compute pivot values, two leading digits and two fractional columns.
Integer division and remainder on the product of the word and the
bucket count suffice. A final store resets the draw cursor in the
unused pivot slot. With N vertices and d pairs the decoder takes
43 + 13N + 46d instructions, excluding pointer setup.

[Input](../Algorithms/Laplacian/Variants/Grid/Input.lean) connects the
generator memory to that decoder. [Loop](../Algorithms/Laplacian/Variants/Grid/Loop.lean)
uses the live degree to advance a single cursor. If the total draw
count fits the buffer, every round can read its row. The accounting adds
four instructions per pivot and retains the charge for each bucket scan.

## End-to-end contracts

For a new algorithm, describe its deterministic input, program, fuel,
buffer address, count and bit width in a [Client](../Algorithms/Machine/Randomness/Sampling/Words/Client.lean).
Prove an event on uniform buffers, then show that each buffer satisfying
the event makes the client halt within fuel with a valid output.
`Client.verify` transfers the event to the random program. It charges
generation of the entire buffer even if the client terminates early.

[Meter](../Algorithms/Machine/Randomness/Sampling/Meter.lean) records actual queries. Erasing
the counter recovers the original program. [Clock](../Algorithms/Machine/RAM/Clock.lean)
charges the full instruction budget if Frontier reports a fault or
timeout. At every prefix it bounds changed cells relative to the input,
including temporary writes. This counts sparse working storage, so
gaps between arrays do not contribute to the count.

## Laplacian solver API

Import [Public](../Algorithms/Laplacian/Variants/Grid/Public.lean) and open
`GraphAlgorithms.Elim.Incidence.Machine.Stream`. Use `cholesky` for a
standalone half-error spectral factor, `solve_words` or `solve_bits` for
arbitrary relative energy accuracy, or `connected` for a centered reference
solution and zero-sum demand. [factor_joint](../Algorithms/Laplacian/Variants/Grid/Factor.lean)
also accepts a tunable factor tolerance in (0, 1/2].

For k ≤ nᵃ, m > 0 and n ≤ 2m, let U = 20000000 (1+a)³ m (1+⌈log₂ n⌉)³.
Use p = ⌈log₂ ⌈1/ε⌉⌉ truncated below at zero. Choose k ≥ 4/δ to
target failure probability δ. Every generated word is counted even if
the solver does not read it. In the bit model take m ≤ nᶜ.

| Model | Query bound Q | Construction | Solve including construction |
|---|---|---|---|
| Uniform words | U | 40Q | 40Q + Up |
| Fair bits | (40(1+a)+2c)(1+⌈log₂ n⌉)U | 40Q | 40Q + Up |

The same bounds hold in expectation and for every clocked run.
With probability at least 1 − 4/k the computation halts within budget
with a correct output. The solver does not certify success at runtime.
A timeout, a fault or an incorrect answer belongs to the failure event.
The factor bound includes sparsity of the triangular matrix.
The [cost proof](../Algorithms/Laplacian/Variants/Grid/Cost.lean)
bounds the buffer by U packed cells and additional changed memory by
21U cells during construction or 21U + Up for the whole solve.
This unconditional bound includes faults and timeouts.
[solve_space](../Algorithms/Laplacian/Variants/Grid/Public.lean) strengthens
the joint guarantee. With probability at least 1 − 4/k the answer meets
the tolerance and the whole solve uses at most 22U additional cells
at every step, independent of p. [Checkpoints](../Algorithms/Machine/Memory/Checkpoint.lean)
locate iteration boundaries in assembled programs.
[Peak](../Algorithms/Machine/Memory/Peak.lean) bounds transient storage by
one iteration's time plus the cells retained between iterations.
[Preconditioned.loop_peak](../Algorithms/Solvers/Preconditioning/Space.lean)
shows that three vectors suffice at those boundaries.

The [width condition](../Algorithms/Laplacian/Variants/Grid/Build.lean)
accounts for addresses including unused gaps and intermediate word products.

## Executable weighted sampling

[Weighted.runs](../Algorithms/Machine/Randomness/Sampling/Weighted/Law.lean) takes the weights
themselves and a packed word from either source. The first pass sums
the weights. The second pass locates the first cumulative sum reaching
the cell's right endpoint and checks the left endpoint against the
previous sum. This works with zero weights and positive total weight.
The algebraic program takes at most 16d + 29 instructions through halt,
including an explicit optional result. Generation is charged separately.

At finite width, none means a larger prefix is needed.
`Weighted.exhaustion` bounds this event and `Weighted.exact_law` proves
convergence of each outcome probability to its normalized weight.
Conditioning on acceptance at a fixed width can change the distribution.
The [uniform rejection sampler](../Algorithms/Machine/Randomness/Sampling/Law.lean) additionally
provides conditional uniformity at a finite cap.

## Stopping early

[Adaptive.law](../Algorithms/Machine/Randomness/Sampling/Adaptive.lean) takes a prefix test and
a proof that extending an accepted prefix cannot change the result. It
transfers any payoff of the output and the actual query count to a
uniform full tape. After the test succeeds no further queries occur.
[Prefix](../Algorithms/Machine/Randomness/Sampling/Prefix.lean) applies the rule to interval
partitions. In this adaptive probabilistic program the expected fair-bit
count is at most ⌈log₂ d⌉ + 4, and the chance of using more than j bits
is at most 2d/2ʲ. The fixed-width RAM routine charges for all generated
bits. Its one-call runtime bound does not assume adaptive stopping.

## Examples and assumptions

- [Parallel-edge graph](../Tests/Laplacian/Discrete.lean) uses both
  sources on one singular system. With k = 16 the failure bound is
  1/4 for relative tolerance 1/10.
- [Sampling checks](../Tests/Foundations/Discrete.lean) prove a
  singleton sampler needs zero queries and a zero weight is never returned.
- [Freivalds](../Algorithms/Matrix/Freivalds/Discrete.lean) uses the same
  generated buffer for matrix-product verification.

The execution model composes two flat programs through shared memory.
The WordRAM begins with parameters in registers and the input occupies
a disjoint prefix of the algebraic RAM. The theorems take the split
count, grid width, buffer dimensions, clock and target precision from
the problem size, confidence and tolerance. They charge both programs,
including halts, under that input convention. No copying of a dense
address range or evaluation of logarithms of real tolerances is assumed
inside the solver. The remaining arithmetic uses exact reals.

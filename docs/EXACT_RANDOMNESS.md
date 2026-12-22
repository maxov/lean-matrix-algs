# Exact randomized RAM and Kyng–Sachdeva

The [public theorems](../Algorithms/Laplacian/Results/KyngSachdeva.lean)
verify factorization and solving from fresh random words or fair bits.
Import `Algorithms.Laplacian.Results.KyngSachdeva` for the uniform solver
or `Algorithms.Laplacian.Results.LowDegree` for Appendix B. Open
`GraphAlgorithms.Elim.Incidence.Machine.Exact`. The [regression examples](../Tests/Laplacian/Online.lean)
use the same singular path with parallel edges for both sources.
The [finite grid implementation](DISCRETE_RANDOMNESS.md) is still available.

## Comparison with the paper

| Paper statement | Verified result | Details |
|---|---|---|
| [Theorem 3.1](https://arxiv.org/pdf/1605.02353#page=5) | `theorem31` | For δ > 1 and 0 < η ≤ 1/2, the spectral sandwich holds simultaneously for every vector. Expected word time and triangular nonzeros are O((δ/η)² m log³ n). The paper allows 2/n^δ failure. The verified schedule gives at most 1/n^δ even when expiry counts as failure. |
| [Theorem B.1](https://arxiv.org/pdf/1605.02353#page=20) | [theoremB1](../Algorithms/Laplacian/Results/LowDegree.lean) | Every returned triangular factor has O((δ/η)² m log³ n) nonzeros. With probability at least 1−1/n^δ the factor is accurate in all directions and construction finishes in O((δ/η)² m log³ n) word time. |
| [Theorem 1.1](https://arxiv.org/pdf/1605.02353#page=2) | `theorem11` and [sparse11](../Algorithms/Laplacian/Results/SparseFactor.lean) | Set δ = 2 and η = 1/2. The joint event includes a cubic-logarithmic sparsity threshold and completion by the deadline. For a symmetric COO input, the bound uses the nonzeros of the full Laplacian. |
| [Theorem 1.2](https://arxiv.org/pdf/1605.02353#page=3) | `theorem12`, `iteration12` and [solver_cost](../Algorithms/Laplacian/Results/Complexity.lean) | For a zero-sum demand b and ε > 0, the result y satisfies ‖y − L⁺b‖_L ≤ ε‖L⁺b‖_L. With p = ⌈log₂⌈1/ε⌉⌉, the word deadline is O(m log³ n (1+p)) at fixed confidence. At inverse-square failure on matrix input the bit deadline is O(m log³ n (1+log n+p)). |

The main statements use n > 1 and connectivity through positive
conductances, as in the [graph model](https://arxiv.org/pdf/1605.02353#page=4).
The multigraph statement charges every record. The sparse statement
allows disconnected graphs with no empty rows for factor construction.
An explicit n-entry diagonal and a dense demand or answer take Ω(n)
space when isolated vertices make the matrix nonzero count smaller
than n. The one-vertex zero matrix has no logarithmic size scale.

[Algorithms 1 and 2](https://arxiv.org/pdf/1605.02353#page=6) choose
a uniform elimination order and independent weighted and uniform edges
from each live row. The proof generates the order by removing a uniform
remaining position each time. The last pivot has no nontrivial edge to
sample. Each conditional law is exact for the chosen number of copies.
The copy schedule below uses larger constants and integer upper bounds
on logarithms. Thus the number of samples can differ from the printed
pseudocode. Similarly, refinement uses 4p steps. The sparse edits encode
the permutation and unit triangular action implicitly. Pivots store
twice the diagonal of the approximant. No dense permutation or inverse
is materialized.

The uniform-pivot deadline has an additional δ factor over the mean.
The low-degree builder implements the alternative pivot rule of
[Appendix B](https://arxiv.org/pdf/1605.02353#page=20) and removes
this factor. The solver continues to use uniform pivots.

Arithmetic uses exact real registers. Time counts Frontier steps
and the register transfer per source invocation. The word width,
source digit size and driver deadline are input-size parameters of the
machine model. The program also computes the digit size and radix from
the encoded data. The driver clocks the flat program, as in the
[execution semantics](../Algorithms/Machine/Randomness/Online/Run.lean). A timeout can
produce an inaccurate answer and is charged in full. The zero fallback
has its own five-word initial header. Space counts changed memory cells
and fixed registers, with random access to uninitialized address gaps.
These results exclude finite-precision arithmetic and block diagonally
dominant extensions.

## Verification checklist

- [x] Prove a reusable exact sampling rule with fixed-width digits, adaptive continuation costs and a finite truncation bound.
- [x] Implement exact uniform sampling on an interleaved flat program and verify its public execution contract.
- [x] Verify an independent algorithm using the new execution contract.
- [x] Link the rule to Frontier random words and fair bits, including rejection, work, memory and termination.
- [x] Implement exact nonnegative weighted sampling.
- [x] Implement the adaptive pivot and clique distribution on the RAM, with linear expected cost per live row.
- [x] Verify exact factor construction, convergence and resource bounds.
- [x] Provide a bounded, always-returning implementation with explicit error accounting.
- [x] Verify parameter preparation, encoded input conventions and initialization.
- [x] Connect sparse matrix nonzeros, parallel records, permutation and pseudoinverse formulations.
- [x] Verify low-degree rejection, deterministic sparsity and a quadratic confidence dependence for the word deadline.
- [x] Compare public execution theorems for 1.1, 1.2, 3.1 and B.1 with the paper.
- [x] Export the APIs, add regression proofs and pass the full build, axiom audit, guides and kernel replay.

## Sampling design

A fresh digit refines the current interval. Ambiguity keeps the old prefix.
Restarting an ambiguous sample from scratch can bias its distribution.
At each finite depth, the total unresolved probability bounds the error
of filling unresolved leaves with any default. An exact computation and
a bounded computation therefore need separate guarantees.

[Radix](../Algorithms/Foundations/Probability/Radix.lean) proves
prefix stability, the exact limiting law and an unresolved mass of at
most 2d/D for d bins and D cells. [Continuation](../Algorithms/Foundations/Probability/Continuation.lean)
charges at most 4dC/D in expectation for further digits of any fixed
radix at least two, when each retry costs at most C. The continuation
can have a different payoff in every bin. The estimate is uniform in
the horizon. [Examples](../Tests/Foundations/Radix.lean) check
a non-dyadic boundary and the price of repeated 8-bit draws.

## Clocked execution

[Online.run](../Algorithms/Machine/Randomness/Online/Run.lean) advances one abstract state
or calls the existing one-word Frontier generator through halt. Each
request pays for the generator and a register transfer. The driver stops
before starting an unaffordable request. A failed step consumes the rest
of the clock. [Accounting](../Algorithms/Machine/Randomness/Online/Accounting.lean) bounds
the actual metered random calls on each path, including stopped paths.

[AverageTime.terminates](../Algorithms/Machine/Randomness/Online/Limit.lean) proves almost-sure
termination from a uniform expected time bound over these clocks. It also
gives a cutoff estimate and an exact-law rule using complementary tests.
[Bound](../Algorithms/Machine/Randomness/Online/Bound.lean) and [Refine](../Algorithms/Machine/Randomness/Online/Refine.lean)
let a continuation proof cover mean time, digit counts, terminal payoffs
and missed deadlines. The deadline mode can charge an unresolved first
word as a failure, while the cost proof follows arbitrarily many retries.

[Flat](../Algorithms/Machine/Randomness/Online/Flat.lean) interleaves Frontier instructions
with calls to the independent digit generator. [Assembly](../Algorithms/Machine/Randomness/Online/Assembly.lean)
embeds structured deterministic proofs at any program offset.

[Contract](../Algorithms/Machine/Randomness/Online/Contract.lean) relates a concrete result to
a mathematical outcome. It yields almost-sure termination, exact limiting
expectations, uniform bounds on the mean clock and metered queries, and
a separate deadline theorem. Every completed output has a witness. A
valid fallback therefore gives a total bounded implementation.

[Uniform](../Algorithms/Machine/Randomness/Online/Uniform.lean) accepts the largest initial
segment of the digit range whose cardinality is divisible by the live
range d. With R ≥ 2d it uses at most two digits in expectation and misses
a one-attempt deadline with probability at most d/R. Its [regression](../Tests/Foundations/Online.lean)
checks probability 1/3 with three-bit digits from either source.

[SampleTrace](../Algorithms/Matrix/RowMajor/SampleTrace.lean) estimates the
trace of a nonempty dense matrix by drawing one diagonal index i and
returning n times A[i,i]. Its contract includes preservation of memory
and at most two digits in expectation. The limiting expectation of the
actual machine value is the trace, including for signed entries.

## Weighted choice

[Interval](../Algorithms/Machine/Randomness/Online/Interval.lean) compiles a locator into a
retry loop. It charges the first lookup according to the actual bin.
[Weighted](../Algorithms/Machine/Randomness/Online/Weighted/Cost.lean) uses a cumulative
array and its positive total. Zero weights are allowed. The flat program
keeps the cell endpoints in field registers, reads independent digits
and accepts exactly when the selected bin contains the whole cell.
For radix R ≥ 6d(7d+67) and R ≥ 2 the linear search uses at most
two digits in expectation, with expected time at most 2C+7d+27 where
C is the source time. A budget of C+7d+25 misses with probability at
most 2d/R. The same API accepts a faster first lookup. The test suite
checks probability 1/3 with weights [2,0,1] on either source.

[Indexed choice](../Algorithms/Laplacian/Sampling/Lookup.lean) shares
the equal-mass table. [Stride.seek](../Algorithms/Machine/Algebraic/Stride.lean)
probes at increasing distances and finishes with a linear search inside
the last bracket. For a row of length d, the first lookup takes at most
7 min(skips, 6(⌊√d⌋+1)) + 50 instructions. Under the ideal distribution
the mean of this bound is at most 57. The retry bound above pays for
linear scans on ambiguous cells.

[Budget](../Algorithms/Machine/Randomness/Online/Budget.lean) shares one deadline across
calls. [Tally](../Algorithms/Machine/Randomness/Online/Tally.lean) carries the work and
sampling calls already paid on an ideal path. [Batch.verify](../Algorithms/Foundations/Probability/Batch.lean)
reduces a product-law proof to a single step and an exit condition.
The step can update the price according to the value just selected.

[Online.clique_spec](../Algorithms/Laplacian/Sampling/Clique.lean)
consumes the live weights and endpoint labels. It builds the cumulative
array and bucket table, draws independent weighted and uniform pairs,
then reuses the table for the emitted weights. Its ideal price for d
edges is (119+2U)d+7S+35 with U = 2C+13 and S the scan charge.
The existing batch mean bound gives E[S] ≤ d. [Representatives](../Algorithms/Laplacian/Sampling/Quantile/Theory/Realize.lean)
identify the resulting edge list with the original star interface in
the proof only. The program reads no real random tickets.

## Exact elimination

[Pivot](../Algorithms/Laplacian/Factor/Uniform/Pivot.lean) draws a uniform
live index and removes that position from the pool. [Round](../Algorithms/Laplacian/Factor/Uniform/Round.lean)
projects the live row, appends the factor data, samples the clique and
commits its edges. [Eliminate](../Algorithms/Laplacian/Factor/Uniform/Eliminate.lean)
follows the exact adaptive law by induction on the remaining pool.
A potential pays for visiting stale records.

[Build](../Algorithms/Laplacian/Factor/Uniform/Build.lean) includes incidence
initialization and packing. The only information in the old supply area
is the digit cardinality immediately before the pool. All unused address
ranges stay uninitialized. [Joint](../Algorithms/Laplacian/Elimination/Theory/Incidence/Joint.lean)
relates the final store and scan count to the original process. The
[execution cost rule](../Algorithms/Laplacian/Execution/Plan.lean)
uses E[draws] and E[scans] ≤ 2(m+n)r(1+⌈log₂ n⌉). Its deadline uses
the respective tail bounds and a separate charge per random choice.

[Factor](../Algorithms/Laplacian/Factor/Uniform/Factor.lean) and
[Solve](../Algorithms/Laplacian/Solve/Program.lean) start at a compact
input containing the graph, the vector and the integer parameters. They
include preparation, execution and halt. [Verified](../Algorithms/Laplacian/Execution/Guarantee.lean)
gives the exact law for bounded observables of the returned data, a
spectral or energy error bound of 1/k on completed paths and a timeout
bound of 3/k plus the sum of per-call risks in expectation. The expected
number of edits is read from the actual output header. These conclusions
also cover a [fallback program](../Algorithms/Laplacian/Execution/Fallback.lean)
which writes a zero factor or vector in 4n+11 steps. Its entire activation
probability counts against bounded accuracy.

[Space](../Algorithms/Machine/Randomness/Online/Space.lean) bounds changed memory on every
prefix, including a private word generator invoked from fixed scratch.
With clock T the bound is T+C cells. The same module proves the metered
query bound pathwise and the expected space envelope.

[Radix](../Algorithms/Laplacian/Execution/Radix.lean) chooses
10+K+3⌈log₂(M+1)⌉ bits per digit for k=2ᴷ and M=(m+n)r. This covers
the product used by the bucket lookup, the retry cost and a total
continuation risk of at most 1/k. The [elimination loop](../Algorithms/Laplacian/Factor/Uniform/Eliminate.lean)
retains the pivot path as a proof witness for the triangular encoding.

[IsMoorePenrose](../Algorithms/Matrix/Core/Theory/Pseudoinverse.lean) gives
the four identities and uniqueness for real rectangular matrices.
[Graph.pinv](../Algorithms/Laplacian/Solve/Theory/Pseudoinverse.lean)
constructs the inverse on the centered subspace, proves both projection
identities and identifies the reference solution for zero-sum demands.

## Appendix B and the low-degree builder

[LowPivot.Result](../Algorithms/Laplacian/Results/LowDegree.lean)
is the conclusion of `theoremB1 G kind conn hn hd he half`. Its
`sparse` field bounds every completed output, including runs where the
spectral test would fail. Its `joint` field charges expiry and spectral
error together. The `cost` field bounds the deadline including source
and fallback overhead, and `word_time` specializes to word randomness.
The unbounded program terminates almost surely. The bounded driver's
`always` and `boundedFailure` fields cover the zero fallback too.

With q live vertices, [eligible](../Algorithms/Laplacian/Elimination/Theory/LowDegree.lean)
keeps exactly those with q times their multi-edge degree at most twice
the sum of current degrees. At least half qualify. The
[RAM test](../Algorithms/Laplacian/Factor/LowDegree/Test.lean) subtracts
stale incidences from the stored row length. The
[update](../Algorithms/Laplacian/Factor/LowDegree/Update.lean) visits each
removed endpoint once. Each self-loop in the new batch decreases the
live degree sum by two. A rejected proposal leaves the pool and all
rows intact. The [rejection rule](../Algorithms/Machine/Randomness/Online/Rejection.lean)
charges at most 2⁻ˡ additional deadline risk per pivot with an allowance
of l proposals. The exact program keeps drawing until it accepts.

The [shared barrier argument](../Algorithms/Laplacian/Concentration/Theory/StoppedElimination.lean)
applies to uniform sampling from a state-dependent subset. Restricting
to half the pool changes the growth exponent from 3 to 6 times the
harmonic sum. The [spectral bound](../Algorithms/Laplacian/Concentration/Theory/LowDegree.lean)
uses a conservative split count. With l = 1+⌈log₂ n⌉+K the
[prelude](../Algorithms/Laplacian/Factor/LowDegree/Prefix.lean) doubles
the reciprocal of the user tolerance before rounding. This gives
r = 256⌈2/η⌉²l². The paper doubles its own split count. The Lean
schedule preserves the asymptotic dependence with different constants.

Write M = (m+n)r and H = 1+⌈log₂ n⌉. Every accepted row has degree
at most 4M/q, so the total number of draws is at most 4MH on every
path. The [joint law](../Algorithms/Laplacian/Elimination/Theory/Incidence/LowDegree.lean)
tracks the capped search charge on those same paths. The
[scan tail](../Algorithms/Laplacian/Elimination/Theory/Incidence/LowWork.lean) adds a term
proportional to (⌊√M⌋+1)l, bounded by a constant times M since l² ≤ M.
The [rates](../Algorithms/Laplacian/Factor/LowDegree/Rates.lean) combine
this with the rejection and digit costs. The fair-bit source has the
same success guarantee and pays the source overhead per digit.

## Computed parameters

[Solver setup](../Algorithms/Laplacian/Solve/Setup.lean) and [factor setup](../Algorithms/Laplacian/Factor/Uniform/Setup.lean)
compose the complete programs. Input is the graph COO arrays, n and n
reserved words, the demand vector, δ, η, ε and one zero word. For
construction use a zero demand and ε=1. For solving use η=1/2.
The uniform programs compute K=3+⌈δ⌉⌈log₂ n⌉, k=2ᴷ implicitly,
r=256⌈1/η⌉²(1+⌈log₂ n⌉+K)² and p=⌈log₂⌈1/ε⌉⌉. They overwrite the
three field parameters with p, r and the radix. Register 22 contains
the proved source bit count at the handoff. The source and RAM width
are indexed by this input size schedule.

[Count](../Algorithms/Machine/IntegerSearch/Count.lean) uses addition for upward
rounding and doubling for logarithms. The solver needs a word for p
even when 2ᵖ exceeds the address range. [Clog](../Algorithms/Machine/IntegerSearch/Clog.lean)
computes integer logarithms and powers with checked word bounds.
[Interpret](../Algorithms/Laplacian/Execution/Interpret.lean) identifies
the unique matrix behind each emitted factor, including its triangular
nonzero count and the permutation identity. [Solve.Interpret](../Algorithms/Laplacian/Solve/Interpret.lean) specializes the
energy guarantee to the Moore–Penrose solution.

## Execution statements

[The results module](../Algorithms/Laplacian/Results/KyngSachdeva.lean) collects theorem31,
theorem11 and theorem12. [ResultBound](../Algorithms/Laplacian/Execution/Result.lean)
packages the exact program, a bound for joint error or expiry, and
the total bounded driver. [Expected](../Algorithms/Machine/Randomness/Online/Expectation.lean)
includes convergence of the expected terminal cost on completed paths.
The exact algorithm has no cutoff. The bounded driver runs to the
proved deadline and substitutes a separately verified result on expiry.

For H = 1+⌈log₂ n⌉ and W = (δ/η)²mH³, [Rates](../Algorithms/Laplacian/Execution/Setup/Rates.lean)
bounds mean construction time and space by a constant times W for
words. The mean triangular nonzero count and mean number of requested
digits are also O(W). The deadline uses O(δW) for uniform pivots.
At η=1/2 the solver adds O(pW) time in expectation for p bits of
solution precision. At fixed δ its deadline is O((1+p)W).
A digit takes one random word or B fair bits, where
B = 10+K+3⌈log₂((m+n)r+1)⌉. The time multiplier including refinement
is 10+p for words and 13+6B+p for bits. The same failure bound
1/n^δ covers both sources and the bounded driver.

## Matrix representations

[Sparse](../Algorithms/Laplacian/Schur/Theory/Sparse.lean) defines a symmetric
COO encoding. Store the row, column and negated entry for each nonzero
above the diagonal, in any order. The row sum fixes the diagonal.
The input graph arrays are exactly these triples. This is an input
format, so no dense scan or sorting pass is implicit. For q triples
the full matrix has between q and n+2q nonzeros. With no empty rows
n ≤ 2q. The [matrix theorems](../Algorithms/Laplacian/Results/KyngSachdeva.lean)
use the full nonzero count. For a multigraph the same encoding of its
Laplacian combines both orientations and parallel weights. Reading the
original list directly costs time in the number of records, which can
be arbitrarily larger. Compression preserves the system and need not
preserve the distribution of the random factors.

[Projection](../Algorithms/Laplacian/Solve/Theory/Projection.lean) identifies
the centered version of any suitable correction operator. For a factor
encoding Z the [sparse correction](../Algorithms/Laplacian/Solve/Correction.lean)
solves Zx = r/2 for consistent residuals r. [iteration12](../Algorithms/Laplacian/Results/Iteration.lean)
proves that the centered output equals the paper's iteration with Z⁺,
along with the relative error for the returned vector.

## Verification record

At code revision `081015e`, `bash scripts/verify.sh` passed 9,771 build
jobs, the dependency and axiom audit of 28,878 declarations, 10 guide
examples, 130 focused imports, 11 public roots and the Frontier checks.
All nine libraries passed kernel replay, including the 1,150 modules
in the regression suite and its dependencies.

# Laplacian factorization and solving

For a graph with positive-weight connectivity and more than one vertex,
solve **Lx = b** with zero-sum demand. Adding a constant to x leaves the
energy unchanged. The solver compares its answer to L⁺b in the energy
seminorm. The iteration theorem also identifies the centered answer.
The program builds one random sparse factor and reuses it for each correction.

Start with the [worked example](../../Examples/Laplacian.lean). Then try the
[three-vertex path](../../Tests/Laplacian/Online.lean) with parallel edges.

```lean
import Algorithms.Laplacian.Results.KyngSachdeva

#check Laplacian.factor_approx
#check Laplacian.factor_sparse
#check Laplacian.solve
#check Laplacian.solve_iteration
#check Laplacian.solve_cost
#check Laplacian.LowDegree.factor_approx
#check Laplacian.LowDegree.factor_sparse
```

## Choose a guarantee

| Public name under `Laplacian` | Original result | What the client gets |
|---|---|---|
| `factor_approx` | [3.1](Results/Factorization.lean) | Uniform pivots. Approximation, expected size and a joint size, time and accuracy guarantee for 0 < η ≤ ½ and δ > 1. |
| `factor_sparse` | [1.1](Results/Factorization.lean) | The uniform result with η = ½ and δ = 2. |
| `solve` | [1.2](Results/Solver.lean) | A Moore–Penrose reference and a [ResultBound](Execution/Result.lean) with relative error ε > 0 and failure budget 1/n^δ. |
| `solve_iteration` | [iteration12](Results/Iteration.lean) | After centering, the output matches the paper iteration with the factor pseudoinverse. |
| `solve_cost` | [solver_cost](Results/Complexity.lean) | At δ = 2, starting from an enumeration of upper-triangle nonzeros, bounds on the deadline including fallback and the expected query budget. |
| `LowDegree.factor_approx` | [B.1](Results/LowDegree.lean) | The low-degree policy gives deterministic sparsity and probabilistic accuracy. |
| `LowDegree.factor_sparse` | [Result.always](Results/KyngSachdeva.lean) | Every supported output of the bounded low-degree driver has the required triangular form and size, including its fallback. |

The verified end-to-end solve uses **uniform pivots**. Appendix B covers
factorization. Import `Algorithms.Laplacian.Results.LowDegree` alone for
the independent numbered result. For matrix inputs see the
[COO factor](Results/SparseFactor.lean) and [COO solve](Results/SparseSolve.lean).

## Source map

Read the [Results](Results/) statements first. To work backwards from a
theorem, follow the first line of its proof to the relevant setup or
execution contract. For a forward reading order use these six steps.

1. [Schur](Schur/) explains elimination of one vertex. [Elimination](Elimination/)
   replaces the fill clique with samples. [Concentration](Concentration/)
   bounds how the spectral error accumulates. The
   [theory import](Theory.lean) stays independent of machine semantics.
2. [Sampling](Sampling/) implements the necessary choices. [Factor](Factor/)
   stores rows and packs the factor. The [shared state](Factor/Common/State.lean)
   records the live pool, row representation and source requirements.
3. Compare one [uniform round](Factor/Uniform/Round.lean) with one
   [low-degree round](Factor/LowDegree/Round.lean). Both reuse
   [storage](Factor/Storage/) and [sampling code](Factor/Common/Sample.lean).
   The latter restricts pivots to control the number of samples on each run.
4. [Execution](Execution/) computes parameters, budgets the run and handles
   expiry. [Solve](Solve/) adds [refinement](Solve/Program.lean) and
   [interprets the answer](Solve/Interpret.lean). The [bounded driver](Execution/Fallback.lean)
   guarantees valid output even when it expires. Expiry counts toward failure.
5. [Variants](Variants/) collects the [finite grid](Variants/Grid/Public.lean),
   [supplied tickets](Variants/Tickets/Radix/Connected.lean) and
   [positive shifts](Variants/Shifted/). Check which input and randomness
   each variant assumes before comparing prices.
6. [Resistance](Resistance/) builds signed demands and estimates pair resistances.
   [Sparsification](Sparsification/) samples and reweights edges using the same table.

## Reading the cost

The [sparse conversion](Results/SparseMatrix.lean) uses
`nnz(L) · (1 + ⌈log₂ n⌉)³` as a common scale. The word source multiplies
this by `10 + precision ε` for the time bound. The bit source uses
`13 + 480 · (1 + ⌈log₂ n⌉) + precision ε`. The query bound uses a separate
multiplier of 1 or `80 · (1 + ⌈log₂ n⌉)`. See [the constants](Results/Complexity.lean).
Here `Job.peak` counts instructions through fallback. It says nothing about
peak memory. Exact-real field operations have unit cost.

## Smoothing and shifted systems

[Solver.ShiftedLaplacian](Solve/Solver/ShiftedLaplacian.lean) instantiates the same normal equation code as the coordinate-list example with an implicit incidence matrix and its transpose. It stores the graph once and the diagonal weights separately. It computes (L + μI)x at a query price of 54m + 36n + 241. With a diagonal preconditioner the assembled solver takes at most 23 + k(54m + 67n + 278) instructions. The action and bound follow from the operator laws.

[The smoothing objective](Solve/Smoothing/Theory.lean) has unique minimizer Px. Gradient descent starting at zero converges for every bound B at least 1 + twice the maximum weighted degree, including disconnected graphs. These mathematical theorems do not require a machine representation.

The [smoothing program](Solve/Smoothing/Work.lean) reads the three edge arrays, the input vector and k. It computes degrees in one scratch vector, takes their maximum (zero on empty input), and reuses the vector for Ly. The iterate starts at zero. Each [update](Solve/Smoothing/Step.lean) overwrites y in place, leaving the graph and input unchanged. `program_error` bounds the distance to any minimizer by (1 − 1/B)ᵏ times its Euclidean norm. `linear` charges at most 15n + 22m + 49 + k(19n + 38m + 30) instructions, including the result header and halt. The checked [unit edge](../../Tests/Laplacian/Smoothing.lean) reaches (1/3, −1/3) in one step within 207 instructions.

## Laplacian refinement

The [projection solver](Solve/Solver/Projection.lean) is a minimal instance for idempotent Laplacians. [Refinement.Basic](Solve/Theory/Basic.lean) starts at zero and adds a correction for b − Lx at each step. The [solver interface](Solve/Solver/Basic.lean) asks for a factor of two improvement in the energy seminorm only on the range of L. The [iteration input](Solve/Solver/Iteration.lean) contains the three edge arrays, a length-prefixed b and k. Consistency is a proof obligation. No solution or prepared solver data is encoded.

For preparation time P and query time Q, [Solver.refinement](Solve/Solver/Work.lean) costs at most P + 4n + 31 + k(Q + 24n + 38m + 37) instructions through halt. Its answer satisfies the relative bound 2⁻ᵏ for every solution. The word bound in `Solver.work` allows space for three vectors and the solver's own scratch. A [two-vertex check](../../Tests/Laplacian/Solver.lean) verifies two iterations, including a zero residual, within 325 instructions.

## Sparse refinement

[Supplied factors](Solve/Refinement/SparseCost.lean) and [degree preconditioning](Solve/Refinement/LocalSolve.lean) support logarithmic word widths. Each of the 4p iterations directly applies the [shifted Laplacian](Solve/Shift.lean) and costs at most 58n + 38m + 34q + 77 for q edits. [Applications.Cut.Uniform](../../Applications/Cut/Uniform/Solver/Sparse.lean) derives the relative energy guarantee and uniform search theorems. The [solver guide](../../docs/history/SPARSE_SOLVER.md) gives the full budgets through halt.

## Resistance queries and spectral sparsification

[Resistance.estimate_all](Resistance/Theory/Driver.lean) takes a graph
connected by its positive-weight edges, 0 < ε ≤ 1, an integer K > 0 and
an integer Y ≥ 1/ε. With failure probability at most 2/K, one table
answers **all** vertex pairs to relative error ε. Average the squared
differences between the two columns and divide by the original scale.
For ℓ(q,K) = 1 + ⌈log₂ q⌉ + ⌈log₂ K⌉ the table uses 128 ℓ(n²,K) Y² rows.
Each row solves a signed incidence demand. [Factor reuse](Solve/Theory/Accelerated.lean)
charges the factor failure only once. The doubled diagonal gives a
preconditioned interval [1/3,1]. For p bits of relative accuracy, each
row uses ⌈9(p+1)/17⌉ Chebyshev iterations.

[Sparsification.sparsify](Sparsification/Theory/Driver.lean) specializes
the sketch to 512 ℓ(m,K) rows, sufficient for half-relative estimates on
edges. For n > 1 and 0 < ε ≤ 1/2, it returns k = 48 ℓ(m,K)(n−1)Y² records
by sampling with replacement. The [edge weights](Sparsification/Theory/Sampling.lean)
are wₑ/(k μₑ) in the original units, where μₑ is proportional to estimated
leverage. With failure probability at most 3/K, the energy of **every**
vector is preserved within factors 1±ε. This follows the sampling method
of [Spielman and Srivastava](https://arxiv.org/abs/0803.0929).
[The finite grid](Sparsification/Theory/Grid.lean) uses ⌈log₂(2mkK)⌉
independent bits per edge draw and gives a total bound of 4/K. Missing
scores count as failure. See [regressions](../../Tests/Laplacian/Sparsification.lean).

[Bounded factor sampling](Solve/Theory/Tape.lean) extends the same model
to fair-bit tapes at every stage. Including factor draw and scan overruns,
`Resistance.estimate_bits` gives 5/K and `Sparsification.sparsify_bits`
gives 7/K. The [signed demand program](Resistance/Random.lean) generates
rm bits and returns r rows of signed demands on the shared-buffer RAM.

With a supplied r by n solution table, [query_run](Resistance/Query.lean)
charges 12r+26 instructions for one rescaled pair. [scores_run](Resistance/Scores.lean)
charges m(12r+21)+35 to produce all m scores.

[Packed solves](Solve/Accelerated/Packed.lean) reuse the same stored factor
for each row. The 32-register program has time, width and peak bounds.
For a supplied nonnegative score vector of length m and positive total,
[the index sampler](Sampling/Quantile/Random.lean) uses bk fair bits and
at most 9m + k(10⌈log₂ m⌉ + 6b + 26) + 27 instructions, including both
halts. Its consumer reads k and 2ᵇ from the prefix. The source starts with
the buffer address, k and b. The [boundary test](../../Tests/Laplacian/Tickets.lean)
checks skipped plateaus at zero and at an exact internal breakpoint.

[General.automatic](Sparsification/Automatic.lean) takes only a graph and
two real numbers, a tolerance 0 < ε ≤ 1 and a failure budget δ > 0.
For every graph it returns a graph on the same vertices with relative
energy error at most ε simultaneously for all potentials, except with
probability at most δ. Missing answers and faults count as failures.
Every positive output edge has positive weight in the input.
Let K and Y be 7/δ and 1/ε rounded up to powers of two, with a minimum
of one. With L = 1 + ⌈log₂(m+n)⌉ + ⌈log₂ K⌉ the output has
min(m, 192 n L Y²) records, at most 768 n L / ε².
When m ≤ 192 n L Y², the program returns the original input slice.
That branch draws zero bits at every clock. Its deadline consists of
tolerance conversion, a one-time polylogarithmic parameter setup and six
further instructions.

[Clipping](Sparsification/Clip.lean) replaces ε by max(ε,1/(m+1)) before
the machine computes its internal accuracy word. Any change forces the
exact return branch, so the same record count and error guarantee hold.
This costs 18 instructions and avoids a precision word growing without
bound as ε decreases. The [uniformity test](../../Tests/Laplacian/GeneralSample.lean)
fixes width and bit allowance before choosing weights or accuracy.

For the [worst-case bounds](Sparsification/Capped.lean) put N = m+2n+2
and H = 1 + ⌈log₂(N−1)⌉ + ⌈log₂ K⌉. Let W be the positive weight spread
rounded up with a floor of one. The fixed program has logarithmic word
width in n+m+K. It uses at most 700516 N H⁴ fair bits. Besides one
polylogarithmic setup in n+m+K, the deadline plus nine is at most
165000002000 N (17 H⁵ + ⌈log₂ W⌉). The same bound covers peak changed
cells through the deadline. These estimates hold uniformly for 0 < ε ≤ 1.

The [bit bound](Sparsification/Metered.lean) also covers prefixes that
end in a fault or extend beyond the success deadline. For the expanded
graph let a = n+1, b = m+n, k be the sampled record count and r be the
number of projection rows. The three terms count the factor tickets,
rb signs and k tickets of ⌈log₂(2bkK)⌉ bits each. The same factor is
reused across all rows. See [the table bounds](Sparsification/Work.lean)
and [the compiler](../../Computation/Parameters/Cache/Metered.lean).

The [integer-input version](Sparsification/AllGraphs.lean) uses the same
solver with K and Y supplied directly. Its input and output work
are bounded by the connected expression below at n+1 vertices, m+n edges,
accuracy parameter 2Y and spread bound 8Y(n+1)(m+1)W. The
[real-tolerance resistance program](Resistance/Automatic.lean) uses the
same input reader with failure parameter 5/δ.

[Resistance.Resident.near_linear](Resistance/NearLinear.lean) takes the graph,
K and Y and constructs a table for all pairs on connected positive support.
For positive K and Y the joint relative error is 1/Y with failure at most
5/K, including failure to finish. Write L = 1 + ⌈log₂(m+n)⌉ + ⌈log₂ K⌉
and W for the ceiling of the positive weight spread, with a floor of one.
Preprocessing uses at most 256 L Y² rows. Besides one polylogarithmic
setup in n+m+K+Y, work and changed space are bounded by a constant times
(m+n+1)L⁴ Y²(L+⌈log₂ Y⌉) + m⌈log₂(32WY)⌉. The [compiler](Resistance/QueryCompiler.lean)
charges only factor tickets and rm signs against the bit budget at any clock.
For real tolerances, [Tolerances.peak](Resistance/Peak.lean) uses the
write footprint of root preparation to omit the term m⌈log₂(32WY)⌉ from
the space bound, including executions ending in failure.
[Resident.run](Resistance/Resident.lean) takes a vertex pair in registers.
With r rows it returns the estimate in at most 12r+20 instructions, with
no new randomness or writes to memory. The table can serve further pairs
on the same simultaneous success event.

[Machine.verified](Sparsification/Width.lean) runs a fixed fair-bit program
on the graph followed by K and Y. For n > 1 and connected positive support,
0 < ε ≤ 1/2, 1/ε ≤ Y and K > 0, it returns
48 (1 + ⌈log₂ m⌉ + ⌈log₂ K⌉) (n−1) Y² reweighted records with
relative spectral error ε. Failure, fault and timeout together have
probability at most 7/K. The [contract](Sparsification/Fixed.lean)
includes the initial reads, compiled arithmetic, all three random tapes,
output and halt. For deadline T, every execution uses at most ⌊T/10⌋
one-bit queries and T+9 changed cells. The width is logarithmic in the
sum of n, m, K and Y. Root refinement depends on the weight spread
only in the instruction count. See the [public regression](../../Tests/Laplacian/FixedSample.lean).

[Machine.near_linear](Sparsification/Work.lean) bounds the connected
program's clock and changed space by a single polylogarithmic setup in
n+m+K+Y plus 165000000000 times
(m+n+1)L⁵ + m⌈log₂(64W)⌉ + n L Y²(L+⌈log₂ Y⌉).
Only the vertex term pays the quadratic accuracy cost. At every clock,
[Dimensions.coins_le](Sparsification/Work.lean) bounds the three tables
of fair bits independently of the weight spread and compiler overhead.

[Augmentation.project_sample](Sparsification/Theory/Augmentation.lean)
allows disconnected support. Add an anchor with a low-weight edge to each
vertex, sample with half the tolerance, then set the sampled anchor weights
to zero and lower the vertex indices. Spectral approximation alone does
not guarantee that the remaining edges were present in the original graph.
The [two-isolate regression](../../Tests/Laplacian/Augmentation.lean)
shows why the proof retains sampling provenance. The deterministic
[setup](Sparsification/Extend.lean) and [projection](Sparsification/Project.lean)
take 13m+47(m+n)+76 and 31k+32 instructions respectively for k records.

[Resistance.prepare_run](Resistance/Prepare.lean) verifies normalization
and the dyadic lower roots through halt. It calls the [Numerics array
kernel](../Numerics/Approximation/RelativeMap.lean). If W bounds the
ratio of positive weights and b = ⌈log₂⌈32W/ε⌉⌉, it takes at most
m(9b+52)+52 instructions, with all writes below address 4m+6.

## Sparsification and elimination

[Rational halving](Schur/Theory/Preparation.lean) constructs the recursive
preconditioner directly from an edge list. It aggregates parallel edges,
retains a star, discards sufficiently light chords and eliminates half the
vertices. The [sharp comparison](Schur/Theory/Spokes.lean) gives a factor
of two. See the [triangle and parallel-edge checks](../../Tests/Laplacian/Halving.lean).
Preparation has a cubic traversal bound. Each query iteration charges at
most 6n² matrix reads and edits. These are abstract counts for the rational
implementation.

[Request.solve](Schur/Machine/Solve.lean) starts from two vectors, a
positive tolerance ε and a dense real network matrix. The matrix must
be symmetric, with nonpositive off-diagonals and nonnegative row sums.
One 33-register program builds the halving chain, materializes its action
and runs Chebyshev through halt. With n rows the instruction bound is

    224n³ + 7n² + 48 + 4n + 43 + ⌈log(2/ε)⌉₊ (28n² + 40n + 67).

Here log is natural. The width is logarithmic in n+2 and peak changed
cells are quadratic, independently of ε. The output has relative error
at most ε in the energy seminorm against any solution, measured from
the initial vector. This covers singular matrices. Inconsistent systems
retain the execution and resource bounds with no accuracy guarantee.
See the [disconnected path](../../Tests/Laplacian/Halving.lean).

[Exact compression](Schur/Coalesce/Work.lean) combines the two orientations of every unordered vertex pair and drops loops and zero totals. With z output edges, the result preserves every quadratic form and satisfies $z\le\min(m,n(n-1)/2)$. It costs at most $52+20n^2+17m+14z$ including halt. The algorithm uses quadratic space. The edge bound can be attained on a complete graph.

[Schur elimination](Schur/Machine/Work.lean) builds a reusable factor from the three edge arrays and a diagonal. [The cut library](../../Applications/Cut/Uniform/Solver/Exact.lean) specializes it to positive shifts and to unshifted, possibly disconnected Laplacians with consistent demand.

[Partial elimination](Schur/Theory/Partial.lean) lifts an approximate inverse on
the surviving coordinates through the exact edits. The spectral interval is
unchanged if it contains one. Zero and repeated pivots are allowed.
[Recursive chains](Schur/Theory/Chain.lean) use this lift after a zero-start
Chebyshev solve at each smaller dimension, with full elimination at the leaf.
`Chain.Valid.approximate` gives relative energy-norm accuracy from local
matrix comparisons. It counts products and elementary edits at every depth.
When local budgets cover those charges and all child calls together consume
at most half the parent budget, `Chain.Geometric.total` bounds the total by
twice the root budget per outer iteration. This query model assumes a
supplied chain and excludes preprocessing, vector operations and RAM costs.
See the [singular two-vertex check](../../Tests/Laplacian/Recursive.lean).

The [discrete solver](Variants/Grid/Public.lean) generates uniform random words or fair bits, verifies factor construction and refinement, and counts queries, time and peak storage. See the [framework guide](../../docs/DISCRETE_RANDOMNESS.md).

For positive diagonal shifts, [Stream.checked_joint](Variants/Grid/Checked.lean) generates the compact stream and checks the final residual. [Stream.agreement](Variants/Grid/Agreement.lean) identifies the output with the indexed checked solver on the joint event for spectral accuracy, draws and scans. The [word and clock bounds](Variants/Grid/CheckedCost.lean) include the threshold load, decoding and final halt. The [source cost](Variants/Grid/Shifted.lean) is separate.

For singular systems with supplied tickets, [the connected solver](Variants/Tickets/Radix/Connected.lean) accepts zero-sum demand. [The general solver](Variants/Tickets/Radix/Solve.lean) handles consistent demand even on disconnected graphs. [The factor theorem](Variants/Tickets/Radix/Paper.lean) gives tunable spectral accuracy and cubic-logarithmic expected size and work. The [verification inventory](../../docs/KYNG_SACHDEVA.md) describes the lossless radix ticket encoding and the [single-field alternative](Variants/Tickets/Laplacian/Solve.lean).

[The randomized builder](Factor/Storage/Builder.lean) processes a uniform pivot from a pool, reads the live row, draws a clique batch and appends the new edges. The [path proof](Factor/Storage/Cost.lean) pays for stale entries, sampling and producing the packed factor. [The law](Elimination/Theory/Incidence/Law.lean) and [the execution bound](Factor/Storage/Measured.lean) use supplied exact-real tickets. [The checked solver](Variants/Shifted/Work.lean) constructs the factor, iterates and tests the residual on one store. See [the solver guide](../../docs/history/SPARSE_SOLVER.md) for the ticket law, simultaneous spectral event, logarithmic split schedule, second moments and step bounds.

[Execution and randomness](../../docs/EXACT_RANDOMNESS.md) ·
[Paper comparison](../../docs/KYNG_SACHDEVA.md) ·
[Regression tests](../../Tests/Laplacian/) · [All chapters](../../README.md#library-guides)

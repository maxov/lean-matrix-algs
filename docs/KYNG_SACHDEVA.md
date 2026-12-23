# Kyng–Sachdeva solver verification inventory

Lean verifies randomized near-linear solves for ordinary singular
Laplacians and for positive diagonal shifts.

## Exact unshifted solver from discrete randomness

Start with the [exact execution guide](EXACT_RANDOMNESS.md) and the
[paper comparison](EXACT_RANDOMNESS.md#comparison-with-the-paper).
Import `Algorithms.Laplacian.Results.KyngSachdeva` and open
`GraphAlgorithms.Elim.Incidence.Machine.Exact`.
[Theorems 1.1, 1.2 and 3.1](../Algorithms/Laplacian/Results/KyngSachdeva.lean)
use independent random words or fair bits, arbitrary nonnegative
conductances and exact-real arithmetic. The algorithm obtains additional
digits on demand. It terminates almost surely. The bounded driver
always returns a well-formed result and includes the probability of
expiry in the same accuracy budget. [Regression clients](../Tests/Laplacian/Online.lean)
use a singular graph with unequal parallel weights.

## Finite grid solver with discrete randomness

[Stream.connected, solve_words and solve_bits](../Algorithms/Laplacian/Variants/Grid/Public.lean)
use a verified Frontier source of uniform words or fair bits and an
exact-real arithmetic program. The solver needs no supplied random real
numbers. For p bits of relative energy accuracy and polynomial confidence
the word model costs O(m log³ n (1+p)).
With polynomially many edges the bit model costs O(m log⁴ n + mp log³ n).
The [framework guide](DISCRETE_RANDOMNESS.md) specifies the clock, width,
failure and working storage bounds. The same guide explains why the
finite-grid solver spends an extra 1/k of failure probability.

## Unshifted solvers with supplied tickets

Both original programs use the Frontier algebraic real RAM and the
[supplied ticket law](../Algorithms/Laplacian/Elimination/Theory/Incidence/Laplacian.lean).

Import `Algorithms.Laplacian.Variants.Tickets.Radix.Connected` and open
`GraphAlgorithms.Elim.Incidence.Machine.Radix`. The theorems include
Frontier execution from the input cells through halt.

| Paper result | Lean entry point | Guarantee |
|---|---|---|
| [Theorem 1.1](https://arxiv.org/pdf/1605.02353#page=2) | [`cubic_cholesky`](../Algorithms/Laplacian/Variants/Tickets/Radix/Factor.lean) and [`factor_joint`](../Algorithms/Laplacian/Variants/Tickets/Radix/Connected.lean) | At half error and polynomial confidence, expected construction work and expected nonzeros are $O(m\log^3 n)$. The joint theorem also bounds spectral error, edit count, nonzeros and time with failure at most $3/k$. |
| [Theorem 1.2](https://arxiv.org/pdf/1605.02353#page=3) | [`paper_solve`](../Algorithms/Laplacian/Variants/Tickets/Radix/Connected.lean) | For a connected graph with $n>1$ and $\sum_i b_i=0$, the returned vector has relative energy error at most any requested $\eta>0$. Both expected work and the joint error/time threshold are $O(m\log^3 n\,(1+p))$ for $k\le n^a$ with fixed $a$. Joint failure is at most $3/k$. |
| [Theorem 3.1](https://arxiv.org/pdf/1605.02353#page=5) | [`paper_factor`](../Algorithms/Laplacian/Variants/Tickets/Radix/Paper.lean) | For $\delta>1$ and $0<\epsilon\le1/2$, the quadratic form of $PCDC^\top P^\top$ is within $1\pm\epsilon$ of the input Laplacian with failure at most $1/n^\delta$. Expected work and nonzeros of the unit lower triangular $C$ are $O((\delta/\epsilon)^2 m\log^3 n)$. |

Here $m$ counts input edge records, including parallel edges. The
$m$-only factor bounds require $m>0$ and that every vertex appears in
the edge list. [Positive-weight connectivity](../Algorithms/Laplacian/Solve/Theory/Connected.lean)
implies this coverage for $n>1$. The same file proves existence and
uniqueness of the centered solution for zero-sum demand. The solver
can return any additive constant. It uses $4p$ refinement steps,
with $p=\mathrm{clog}_2\lceil1/\eta\rceil$. Division at a zero pivot is
guarded. The proof works directly in the energy seminorm.

For any nonnegatively weighted input including disconnected or empty
graphs, take an integer $k>0$, set $\ell=1+\mathrm{clog}_2 n+\mathrm{clog}_2 k$ and
$r=1024\ell^2$. Supply the [input cells](../Algorithms/Laplacian/Variants/Tickets/Radix/Input.lean)
and word width at least `logWidth 12 (scale n m r p)`.
[`cubic_solve`](../Algorithms/Laplacian/Variants/Tickets/Radix/Solve.lean) gives

$$
T=5000000(m+n+1)\ell^3(1+p),\quad
\mathbb E[J]\le T,\quad
\Pr[J>T\text{ or }\|y-x\|_L>2^{-p}\|x\|_L]\le 3/k
$$

for every exact solution $x$ of $Lx=b$. The time $J$ and vector $y$
refer to the same execution, which halts on every tape. The
[scan tail](../Algorithms/Laplacian/Elimination/Theory/Incidence/ScanTail.lean) charges
the cumulative search work on the same path as the spectral event and
draw count. No independence between the three events is assumed.

The RAM returns ordered sparse edits and doubled pivots. The permutation
and the triangular matrix are mathematical interpretations of this
output. The program never materializes the dense matrix or an inverse.
The theorem counts the work of reading tickets, including exact radix
decoding. It assumes the requested representation is supplied.
[The construction section](#expected-construction-time) explains both encodings.

## Single-field tickets

Start at [`Laplacian.near_linear`](../Algorithms/Laplacian/Variants/Tickets/Laplacian/Solve.lean).
The namespace is `GraphAlgorithms.Elim.Incidence.Machine.Laplacian`.
For a nonnegatively weighted graph, take any consistent demand $b$, precision
$p$ and confidence parameter $k>0$. Write $c(t)=\mathrm{clog}_2(t)$,
$\ell=1+c(n)+c(k)$ and $h=1+c(m+n)+c(k)$. Use $r=1024\ell^2$ copies,
the [supplied ticket law](../Algorithms/Laplacian/Elimination/Theory/Incidence/Laplacian.lean)
and the theorem's logarithmic word width.

* The [input](../Algorithms/Laplacian/Variants/Tickets/Laplacian/Input.lean) contains the
  graph, padding, demand, precision, copy count and tickets. The program
  spends $4n+15$ instructions initializing zero shifts. It constructs the
  factor, refines from zero and halts with a vector on **every** tape.
* The expected instruction count through halt is at most
  $T=16000000(m+n+1)h^3(h+p)$. With probability at least $1-2/k$ the
  **same run** takes at most $T$ instructions and returns $y$ satisfying
  $\|y-x\|_L\le 2^{-p}\|x\|_L$ for **every** $x$ solving $Lx=b$.
  [`Graph.Relative`](../Algorithms/Graph/Basic/Theory/Approximation.lean) is
  vacuous for inconsistent demand. The program does not check consistency.
  `solve_trial` also gives a single event for all demands and precisions.
  For any requested $\eta>0$, `solve_epsilon` uses the
  [precision word](../Algorithms/Laplacian/Elimination/Theory/Parameters.lean)
  $p=c(\lceil1/\eta\rceil)$.
* [`factor_trial`](../Algorithms/Laplacian/Variants/Tickets/Laplacian/Factor.lean)
  handles any $0<\epsilon\le1/2$ with $r\ge 16(4\ell/\epsilon)^2$.
  For the action $B$ of the stored edits and **half** the stored diagonal
  $D$, the quadratic form of $B^{-1}D B^{-\top}$ lies between
  $(1-\epsilon)L$ and $(1+\epsilon)L$ with failure probability at most
  $1/k$. The expected number of stored edits is at most
  $2(m+n)r(1+c(n))$, including unsuccessful runs.
* [`cholesky_trial`](../Algorithms/Laplacian/Variants/Tickets/Laplacian/Cholesky.lean)
  identifies the matrix $C=B^{-1}$ represented by the output. It is
  [unit lower triangular in pivot order](../Algorithms/Laplacian/Schur/Theory/Triangular.lean).
  The proof gives the spectral bound for $CDC^\top$ in the original
  coordinates and bounds expected nonzeros of $C$ by
  $n+2(m+n)r(1+c(n))$. With $r=256\lceil1/\epsilon\rceil^2\ell^2$
  and $k\le n^a$, `cubic_size` bounds this by
  $(1+512\lceil1/\epsilon\rceil^2(1+a)^2)(m+n)(1+c(n))^3$.
* [Singular concentration](../Algorithms/Laplacian/Concentration/Theory/Singular.lean)
  uses a positive regularizer only in the proof and sends it to zero.
  Every original vertex remains eligible to pivot. The auxiliary vertex
  is isolated. [Refinement](../Algorithms/Laplacian/Solve/Theory/Singular.lean)
  proves that a zero pivot has zero transformed residual on a consistent
  system. No connectivity test, supplied inverse or choice of additive
  constant is needed.
* [Regression proofs](../Tests/Laplacian/Laplacian.lean) check a
  three-vertex path with unequal parallel weights. They bound the energy
  error by $1/32$, test a factor at tolerance $1/4$ and check that the
  returned factor has zero energy on constant vectors on the success event.
  The radix tests check a bucket-boundary correction, the expected
  construction bound and a solve at relative tolerance $1/10$ against
  the centered solution.

## Positive shifts

Fix $A=L_w+\operatorname{diag}(d)$ on $n$ vertices and $m$ input edges.
[SDD.Bounds](../Applications/Cut/Uniform/Solver/Theory/SDD.lean) requires
$0<L\le d_i\le D$ and $0\le w_e\le W$. The [graph type](../Algorithms/Graph/Basic/Theory.lean)
allows parallel edges, loops and isolated vertices. No connectivity or
degree domination hypothesis is needed for the sampled solve.

Write $c(t)=\mathrm{clog}_2(t)$, $\ell=1+c(n)+c(k)$ and
$h=1+c(m+n)+c(k)$. For integer $k>0$, supply the split count $r=1024\ell^2$,
a ticket array drawn under the [finite trial law](../Algorithms/Laplacian/Elimination/Theory/Incidence/Law.lean)
and [sufficient word width](../Algorithms/Laplacian/Variants/Shifted/Cost.lean).
The program performs the splitting.

* [log_builder](../Algorithms/Laplacian/Factor/Storage/Certified.lean) bounds the chance
  of failing to produce a good stored factor by $1/k$.
* [near_trial](../Applications/Cut/Uniform/Solver/NearLinearTrial.lean) bounds the
  chance of either excessive work or inaccurate output by $2/k$.
  On the same successful tape, **every** right-hand side $b$ and precision
  $p\in\mathbb N$ satisfy $\|y-x\|_A\le 2^{-p}\|x\|_A$ for $Ax=b$.
  The [quantifiers](../Applications/Cut/Uniform/Solver/SampledTrial.lean) give a
  separate execution and budget for each request. The matrix stays fixed.
* [near_bigO and expected_near](../Applications/Cut/Uniform/Solver/NearLinearWork.lean)
  give $O((m+n+1)h^3(h+p))$ instructions for the checked budget and for
  expected executed work, including rejected runs. For $p=O(h)$ this is
  $O((m+n+1)h^4)$. The probability bound describes finishing within budget.
  The program can continue past that budget.

## Proof inventory

| Stage | What Lean establishes | Proof entry points |
|---|---|---|
| Clique sampling | One weighted and one uniform incident copy per draw give the correct Schur energy in expectation. The batch handles parallel copies, coincident endpoints and zero degree. | [sampled_schur](../Algorithms/Laplacian/Schur/Theory/Clique.lean), [update_mean](../Algorithms/Laplacian/Sampling/Clique/Theory/Batch.lean) |
| Elimination | Splitting preserves the Laplacian. On each path the edits diagonalize the perturbed system in quadratic form. Even for a plain graph there is a pathwise identity with an error term. | [Path.diagonal](../Algorithms/Laplacian/Elimination/Theory/Process.lean), [Trace.energy](../Algorithms/Laplacian/Schur/Theory/Error.lean) |
| Grounding and factor | A new ground vertex represents the shifts and stays out of the pivot pool. Projecting away ground gives the factor for $A+E$. On the event $\lvert x^\top E x\rvert\le x^\top A x/2$ for every $x$, pivots are positive and doubling them gives $A\preceq H\preceq3A$. | [Ground](../Algorithms/Laplacian/Schur/Theory/Ground.lean), [Path.factor](../Algorithms/Laplacian/Elimination/Theory/SampledFactor.lean), [Good](../Algorithms/Solvers/Factorization/Theory.lean) |
| Concentration | Splitting bounds edge leverage. A stopped trace-exponential argument proves the simultaneous spectral event at the stated copy count. The stopping rule is used only in the proof. | [Leverage](../Algorithms/Laplacian/Elimination/Theory/Leverage.lean), [spectral_tail](../Algorithms/Laplacian/Concentration/Theory/StoppedElimination.lean), [log_spectral](../Algorithms/Laplacian/Elimination/Theory/LogarithmicSplit.lean) |
| Work and factor size | For $M=(m+n)r$, expected draws and edits are each at most $2M(1+c(n))$. Draws exceed $8(M+1)\ell$ with probability at most $1/k$. The joint theorem uses a union bound. | [expected_setup](../Algorithms/Laplacian/Elimination/Theory/Process.lean), [draws_tail](../Algorithms/Laplacian/Elimination/Theory/DrawTail.lean), [joint_failure](../Applications/Cut/Uniform/Solver/NearLinearTrial.lean) |
| Random inputs | The pivot and pair samplers implement their respective probability bins. A finite law on representative ticket arrays matches the mathematical elimination recurrence for every terminal statistic. | [PivotDraw](../Algorithms/Laplacian/Elimination/PivotDraw.lean), [Quantile law](../Algorithms/Laplacian/Sampling/Quantile/Law.lean), [trial_law](../Algorithms/Laplacian/Elimination/Theory/Incidence/Law.lean) |
| RAM execution | The builder reads the graph and tickets, scans live and stale records and packs edits and pivots. The solver applies this factor and halts on every valid tape of sufficient word width. Accuracy depends on the spectral event. | [builder_spec](../Algorithms/Laplacian/Factor/Storage/Builder.lean), [measured](../Algorithms/Laplacian/Factor/Storage/Measured.lean), [solve_execute](../Algorithms/Laplacian/Variants/Shifted/Work.lean) |
| Iteration | A good factor contracts squared energy error by at least a third per step. Starting at zero, $4p$ steps suffice. The stored factor survives a query. | [contraction and accuracy](../Algorithms/Solvers/Factorization/Theory.lean), [sparse_query and build_and_query](../Applications/Cut/Uniform/Solver/Sparse.lean) |
| Residual check | The bit tests $\|Ay-b\|_2^2\le\tau^2$ on every tape. On loop-free graphs with $d_i\ge1$ and $\tau\ge0$, acceptance certifies $\|y-x\|_2\le\tau$ even on a bad tape. High-probability acceptance requires an RHS norm bound and sufficient precision. | [verdict](../Applications/Cut/Uniform/Solver/CheckedAlgorithm.lean), [accepted_error](../Applications/Cut/Uniform/Solver/CheckedTrial.lean), [checked_near_trial](../Applications/Cut/Uniform/Solver/NearLinearTrial.lean) |
| Cut applications | The rate and stopped-walk precision schedules meet the checked trial hypotheses for individual eligible systems. | [rate_trial and walk_trial](../Applications/Cut/Uniform/Solver/PaperSolve.lean) |

## Expected construction time

[`Radix.cubic_cholesky`](../Algorithms/Laplacian/Variants/Tickets/Radix/Factor.lean)
gives $O(m\log^3 n)$ expected Frontier instructions through halt for
fixed tolerance and polynomial confidence. It counts the original edge
list, including parallel edges. The theorem assumes at least one edge
and that every vertex appears in the list, so $n\le2m$.
`Radix.cholesky_trial` and `Radix.cubic_work` give the more general
$m+n$ version, including empty graphs.

The two programs take the same exact [ticket supply](../Algorithms/Laplacian/Elimination/Theory/Incidence/Supply.lean)
and use the same finite law for every choice of bin representatives.
They differ in how the ticket supplier writes edge tickets to memory.

* The single-field program reads $u\in[0,1)$ directly. Its binary
  searches incur an extra $\log(2+(m+n)r)$ factor.
* [The radix input](../Algorithms/Laplacian/Variants/Tickets/Radix/Input.lean) splits
  $Mu$ into a word and a fractional field element, where $M=(m+n)r$
  is the static row capacity. [`digit_equiv`](../Algorithms/Laplacian/Elimination/Theory/Incidence/Digit.lean)
  proves this representation bijective for $M>0$. When $M=0$ there are
  no edge tickets. The supplier needs no graph weights or pivot history.
  Conversion from an existing single-field array is outside this bound.
  The RAM has no field-to-word floor operation.
* [The reader](../Algorithms/Laplacian/Sampling/Quantile/Bucket/Read.lean) uses word
  division and one field comparison to locate the correct uniform bucket
  at the current degree. The program [builds a table](../Algorithms/Laplacian/Sampling/Quantile/Bucket/Table.lean)
  by a single forward pass. It [tests the last candidate](../Algorithms/Laplacian/Sampling/Quantile/Bucket/Lookup.lean)
  before scanning from the first. [The expected scan count](../Algorithms/Laplacian/Sampling/Quantile/Theory/Bucket.lean)
  is at most one skipped endpoint per draw. [`lap_scan_mean`](../Algorithms/Laplacian/Elimination/Theory/Incidence/Scan.lean)
  extends this to every round of the adaptive process.
* [The path cost](../Algorithms/Laplacian/Variants/Tickets/Radix/Build.lean) counts live
  and stale records, index reads, scans, edits and packing. The proof
  obtains a suitable permutation from the elimination order. The RAM
  returns sparse edits and pivots without a separate permutation array.

## Model boundaries and related work

* **Randomness, storage and precision.** For $M=(m+n)r$ the
  [supplied tape](../Algorithms/Laplacian/Elimination/Theory/Incidence/Laplacian.lean)
  contains $n+1$ pivot tickets and $2(n+1)M$ edge tickets. The radix
  input uses one extra word per edge ticket. The program pays for ticket
  reads and for the memory it writes. Generating the tape is outside that
  bound. The [row layout](../Algorithms/Laplacian/Factor/Storage/Setup/Layout.lean)
  reserves $(n+1)M$ records per row and uses initialized prefixes.
  The finite grid solver generates a packed buffer. The exact solver
  generates fresh digits as needed and pays for each source invocation.
  Both count sparse memory writes including initialization.
  Finite-precision arithmetic and end-to-end bit complexity remain open.
* **Adaptive use.** [capped_solver](../Applications/Cut/Uniform/Solver/Theory/VerifySolve.lean),
  [retry bounds](../Applications/Cut/Uniform/Trials/Theory/Retries.lean) and
  [Work.capped](../Applications/Cut/Uniform/Complexity/Theory/Capped.lean) already
  prove conditional results. To apply them to the sampled RAM solver,
  supply the trial law conditional on reaching each attempt, implement
  interruption and retry, and compose accepted results with the adaptive
  trace. Uniformity in $b$ and $p$ leaves the changing matrix to handle.

See the [sparse solver guide](history/SPARSE_SOLVER.md) for instruction formulas,
alternate variance estimates and worked examples.

## Implementation checklist

See the [exact execution checklist](EXACT_RANDOMNESS.md#verification-checklist) and the [finite grid checklist](DISCRETE_RANDOMNESS.md#checklist).

The implementation takes the direct singular route. All original vertices
remain eligible for elimination. Zero shifts leave the auxiliary vertex
isolated. The exact coordinates used in the proof never enter the RAM input.

- [x] Prove [seminorm refinement](../Algorithms/Laplacian/Solve/Theory/Singular.lean)
  for every solution, including zero pivots and multiple components.
- [x] Prove simultaneous spectral error for unshifted elimination and
  configurable factor tolerance.
- [x] Connect the stored factor and its size to the same random tape.
- [x] Verify the uniform RAM solve, expected work and joint work/accuracy tail.
- [x] Prove the permuted triangular matrix guarantee and cubic-logarithmic expected sparsity.
- [x] Match cubic-logarithmic expected construction work with radix tickets.
- [x] Connect the radix builder to refinement and bound the scan tail.
- [x] State the real confidence exponent and permuted matrix bounds.
- [x] Prove consistency and a centered reference solution from zero-sum demand.
- [x] Add regression proofs and update the guide.
- [x] Run the full verification suite on the singular solver and triangular
  factor theorem. At `f640a60` the build, audit of 24,639 declarations,
  guide checks and kernel replay of all nine libraries passed.
- [x] Repeat the verification suite after the construction optimization.
  At `040ec89`, `bash scripts/verify.sh` passed all 9,489 build jobs,
  the audit of 25,193 declarations, guide and Frontier checks and kernel
  replay of all nine libraries. The updated topic index also passed
  `scripts/check-tutorials.py` with 120 focused imports.

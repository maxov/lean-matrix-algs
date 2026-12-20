# A sparse solver for the uniform cut library

The two systems in the cut algorithm have the form $A=\operatorname{diag}(d)+L_w$ with $d_i>0$. A stopped walk uses $d_i=1$ and a rate update uses $d_i=1/h_i$. The output should satisfy

$$
\lVert y-x\rVert_A \le 2^{-p}\lVert x\rVert_A,\qquad Ax=b.
$$

This is [`UniformCut.SDD.Approx`](UniformCut/SDD.lean). The exact [`Electrical.ShiftedSolver`](GraphAlgorithms/ShiftedSolver.lean) has a different contract. Its equalities cannot be used directly for approximate answers.

## What works now

| Input | Verified result | Structured RAM budget |
| --- | --- | --- |
| Weighted edge list, positive shifts with $d_i\ge\deg_w(i)$, RHS and precision $p$ | [`RAM.dominant_solve`](UniformCut/SparseSolve.lean) computes its own diagonal preconditioner and returns an approximate answer. | $19n+22m+84+4p(58n+38m+77)$ |
| General positive shifts plus a good factor with $q$ elimination operations | [`RAM.sparse_query`](UniformCut/SparseSolve.lean) returns an approximate answer and preserves the factor for future queries. | $4n+39+4p(58n+38m+34q+77)$ |
| Any successful factor builder with a size bound and RAM cost $T$ | [`RAM.build_and_query`](UniformCut/SparseSolve.lean) composes the builder and the query. | $T$ plus the query budget |
| Edge list, positive shifts, RHS, precision and supplied exact-real tickets with the logarithmic split schedule below | [RAM.near_trial](UniformCut/NearLinearTrial.lean) gives relative accuracy $2^{-p}$ and a joint step bound with probability at least $1-2/k$. | $O((m+n+1)h^3(h+p))$ with $h=1+\mathrm{clog}_2(m+n)+\mathrm{clog}_2 k$. [The expected bound](UniformCut/NearLinearWork.lean) includes verification. |
| Edge list, positive shifts, RHS, precision, split count and exact-real tickets | [RAM.solve_failure](UniformCut/SampledTrial.lean) bounds the chance of missing accuracy or exceeding $T>0$ steps by $8nH_n/r+\mathrm{allowance}/T$. | [Expected setup bound](GraphAlgorithms/Banked/IncidenceMeasured.lean) plus the query budget at the expected draw bound gives the allowance. |
| Same inputs on a loop-free graph with a norm bound and sufficient precision for threshold $\tau$ | Both [RAM.checked_near_trial](UniformCut/NearLinearTrial.lean) and [RAM.checked_trial](UniformCut/CheckedTrial.lean) include an accept bit for the raw residual. | Add $30+32n+40m$ steps. |
| Edge list, any positive shifts and RHS | [`RAM.Exact.sdd_solve`](UniformCut/ExactElimination.lean) builds a factor and solves exactly. | $117+63n+75n^2+24n^3+62m$ including halt |
| Same inputs with zero shifts and consistent RHS | [`RAM.Exact.lap_solve`](UniformCut/ExactElimination.lean) returns a solution even for disconnected graphs. | Same bound |

Here `RAM` abbreviates `UniformCut.RAM`. The first row is a standalone solver. Its runtime is nearly linear for logarithmic precision. The second row is nearly linear when $p$ is polylogarithmic and $q$ is nearly linear in $m+n$. The sampled solver now handles arbitrary positive shifts in nearly linear work at logarithmic precision and polynomial inverse failure probability. This result uses the finite law of exact-real tickets described below.

The [tests](UniformCut/SparseChecks.lean) prove accuracy $1/8$ for every right-hand side on two small graphs. The four-vertex path with shift two meets the first condition. The three-vertex path with unit shift violates it at the middle vertex. For that case Lean verifies a supplied two-operation factor by an exact quadratic-form identity. Its second operation reads a value written by the first.

## Phase A — deterministic elimination

For a pivot $k$ with diagonal $a>0$, the [Schur update](GraphAlgorithms/Schur.lean) adds $w_{ik}w_{kj}/a$ to each remaining edge $ij$. The eliminated row and column become zero. [`graph_after_pivot`](GraphAlgorithms/SchurGraph.lean) realizes the result as a graph Laplacian using all ordered pairs. The [factorization](GraphAlgorithms/ExactFactor.lean) retains $a$ separately at coordinate $k$ and appends the [nonzero elimination operations](GraphAlgorithms/Pivot.lean). For every prefix of any vertex order, Lean proves $BAB^\top=M$, where $B$ applies the operations so far and $M$ is the remaining system with past pivots on its diagonal. Once every vertex has appeared, $M$ is diagonal.

A zero pivot implies an isolated row. For $Lx=b$, [`solve_iff`](GraphAlgorithms/ExactFactor.lean) requires the entries of $Bb$ at zero pivots to vanish. The RAM theorem assumes $\exists x,\ Lx=b$ and returns a solution without prescribing additive constants. [The builder](GraphAlgorithms/SchurFinish.lean) stores one in each zero pivot slot, which leaves the solution unchanged on consistent inputs. Frontier faults on division by zero. The [column scan](GraphAlgorithms/SchurWrite.lean) tests the pivot and writes a zero multiplier without dividing in that branch.

The [Frontier program](GraphAlgorithms/SchurWork.lean) reads three edge arrays, a shift vector and a right-hand side. It eliminates vertices in natural order. Setup assembles the matrix, [records operations](GraphAlgorithms/SchurEdits.lean), [updates all $n^2$ entries per pivot](GraphAlgorithms/SchurRow.lean) and [compacts the result](MatrixAlgorithms/Compact.lean). For $q\le n^2$ edits its budget is $79+43n+27n^2+24n^3+14q+62m$. An [exact query](GraphAlgorithms/SchurCall.lean) takes at most $37+20n+34q$ instructions and preserves the factor. Register 16 points to the length-prefixed answer. The uniform search theorem uses logarithmic word width with constant 9.

The [regression proofs](UniformCut/ExactChecks.lean) cover a middle pivot producing conductance $1/2$, a split edge with unequal weights, automatic setup on the unit-shift chain, the four path voltages $(6,5,2,1)/7$, a disconnected singular system and the empty graph.

## From sampled pivots to a factor

[`sampled_schur`](GraphAlgorithms/SchurClique.lean) connects [the finite expectation calculation](GraphAlgorithms/CliqueSample.lean) to the actual pivot. Given the positive incident edge copies of an ungrounded pivot, removing its star and inserting the sampled clique gives the Schur energy in expectation for every vector. Parallel copies can have different weights.

[`Trace.energy`](GraphAlgorithms/SchurError.lean) allows each step to add an error matrix supported on the remaining vertices. Write $E$ for their sum in the original coordinates. At the end the factor diagonal satisfies $D=B(A+E)B^\top$. The probability proof therefore has one target,

$$
\forall x,\qquad |x^\top E x|\le \tfrac12 x^\top A x.
$$

For positive shifts, `Trace.preconditioner` proves this condition implies positive pivots and a `Good` factor after doubling $D$. [Grounding](GraphAlgorithms/SchurGround.lean) adds vertex 0 and $n$ shift edges. Deleting its row and column recovers the shifted system. `grounded_preconditioner` transfers the bound when the pivot sequence leaves ground in place. The implemented pool is uniform over the remaining non-ground vertices. The variance proof below uses exactly that pivot law.

## Phase B — randomized sparse elimination

[`Elim.setup`](GraphAlgorithms/Banked/SampledFactor.lean) adds the ground and [splits positive edges](GraphAlgorithms/Banked/Multiedges.lean) into $r>0$ equal copies. Zero weights disappear. The initial Laplacian is unchanged. [`Elim.run`](GraphAlgorithms/Banked/RandomElimination.lean) evaluates a final statistic by finite expectations. At each step it chooses a uniform remaining vertex, then a fresh batch of pairs conditional on its incident list. Ground stays out of the pivot pool.

For $d$ incident non-loop copies, [`Elim.update`](GraphAlgorithms/Banked/CliqueBatch.lean) removes the star and inserts exactly $d$ sampled edges. Loops are inert and parallel copies remain distinct. A zero-degree pivot has one empty batch of probability one. [`Valid.next`](GraphAlgorithms/Banked/SampledPivot.lean) verifies the elimination trace for every possible batch, and `update_mean` gives the expected Schur energy of the updated graph for every vector.

### What Lean counts

Let $k$ be the initial number of eligible vertices and $M$ an upper bound on copies after splitting. Use $M=mr$ for a plain graph or $M=(m+n)r$ for a shifted system. Each update keeps the length of the mathematical edge list unchanged, counting inert loops. The physical rows also contain stale entries. With $j$ vertices left, the sum of their incident counts is at most $2M$. A uniform pivot therefore has conditional expected degree at most $2M/j$. Summing proves

$$
\mathbb E[\text{draws}],\quad \mathbb E[\text{factor edits}]
\ \le\ 2M(1+\lceil\log_2 k\rceil).
$$

Lean uses `Nat.clog 2`, including zero for an empty pool. The [projected factor](GraphAlgorithms/Banked/SampledFactor.lean) drops operations on ground. [`UniformCut.RAM.sampled_query`](UniformCut/SampledSolve.lean) proves the existing query contract once the accumulated error satisfies `Small` and the factor is stored.

### Measured sampling programs

Both programs use the [extended structured machine](MODEL.md) for natural quotient in binary search. The bounds use the same execution for steps, return values and peak natural values. The latter include addresses and counters, and do not measure allocated storage.

| Kernel | RAM steps at most | Input and output |
| --- | --- | --- |
| [`Pool.measured`](GraphAlgorithms/Banked/PivotPool.lean) | $37+37\lceil\log_2 j\rceil$ | For $j>0$, select one slot, return its vertex, copy the last label into the slot and decrement the size. |
| [`RAM.measured_batch`](GraphAlgorithms/Banked/CliqueRAM.lean) | $21+d(87+62\lceil\log_2 d\rceil)$ | Scan the $d$ weights, search the cumulative sums for the weighted and uniform draws, then emit both endpoints with conductance $w_iw_j/(w_i+w_j)$. |

The pivot program reads natural bank 20 cell 0 for the size, bank 19 for distinct labels and scalar bank 18 cell 0 for the ticket. It writes the chosen label to natural bank 18 cell 0. The batch [input layout](GraphAlgorithms/Banked/Quantile.lean) requires $d$ and `Nat.clog 2 d` in natural bank 8 cells 0 and 1. Bank 9 holds endpoint labels in natural cells and weights in scalar cells. Scalar banks 10 and 11 contain two length-$d$ tape blocks. The [composed algorithm](GraphAlgorithms/Banked/CliqueRAM.lean) writes labels in natural banks 16 and 17 and weights in scalar bank 16. It uses `Algorithm.comp` with a shared prepared layout and the program's write region.

Each ticket is an independent exact real in $[0,1)$. [`Quantile.law`](GraphAlgorithms/Banked/QuantileLaw.lean) proves the volume of each joint output event equals its product mass, including when $d=0$. [`from_tapes`](GraphAlgorithms/Banked/SamplingWork.lean) connects both measured output laws to the finite recurrence. [Regression proofs](GraphAlgorithms/Banked/SamplingChecks.lean) cover unequal weights, equality at both kinds of cumulative boundaries, a prescribed pair of edges with mass $3/64$ and the exact 21-step empty batch.

[`expected_charge` and `cap`](GraphAlgorithms/Banked/SamplingWork.lean) bound the expected sum of the two kernel budgets and the probability of exceeding a chosen limit. Writing $h(x)=\mathrm{clog}_2(x)$, the expected sum is at most

$$
k(37+37h(k))+21k+(87+62h(M))\,2M(1+h(k)).
$$

### Complete construction on the RAM

[`Incidence.builder_spec`](GraphAlgorithms/Banked/IncidenceBuilder.lean) starts with the ordinary shifted-system input, reads the split count $r>0$ from natural header cell 4, and restores the original dimensions and precision. [`Incidence.implementation`](GraphAlgorithms/Banked/IncidenceAlgorithm.lean) packages the same program as a `Realization` with unambiguous input and output layouts. Raw pivots may be zero on a bad tape. The `Small` hypothesis certifies positivity and the factor inequalities.

* [Initialization](GraphAlgorithms/Banked/IncidenceGround.lean) reads the $m$ original edges and the $n$ shifts directly. Each positive copy appends two directed records unless its endpoints coincide. Row lengths use bank 21, neighbors and weights use bank 22, and deletion flags use bank 23.
* [Pivot scans](GraphAlgorithms/Banked/IncidenceScan.lean) skip deleted neighbors and compact the live row. The [loop proof](GraphAlgorithms/Banked/IncidenceLoop.lean) charges 42 steps per scanned entry. Each inserted edge adds at most two entries to the rows still to be visited. With $M=(m+n)r$ and $D$ total pair draws, all scans together cost at most $84(M+D)$ in entry processing. Fixed loop costs are charged separately.
* [Tape loading](GraphAlgorithms/Banked/IncidenceTape.lean) uses scalar bank 24 for pivot tickets and 25 and 26 for the two draws. Each vertex has a disjoint row. The layout reserves $n+1$ pivot tickets and two arrays of $(n+1)M$ exact reals. Only $n+2D$ of these inputs are read. The step count includes the reads and copies. Providing the random input arrays is an assumption.
* [Factor emission](GraphAlgorithms/Banked/IncidenceEmit.lean) skips ground and writes one operation per remaining live copy. [`raw_action` and `transpose_action`](GraphAlgorithms/Banked/IncidenceColumn.lean) prove that retaining parallel contributions separately gives the same action as the combined column in both directions. No neighbor sorting is needed.

For $h(x)=\mathrm{clog}_2(x)$, let $I=16+7n+3+8(n+1)+8+(m+n)(37+72r)$. The [expected setup budget](GraphAlgorithms/Banked/IncidenceWork.lean) is

$$
I+9+84M+n(113+37h(n))+(332+62h(M))\,2M(1+h(n)).
$$

This grows as $O(1+n\log(2+n)+M\log(2+n)\log(2+M))$. The factor $\log(2+n)$ comes from summing the expected degrees of uniform pivots. The factor $\log(2+M)$ comes from binary searches in cumulative weights. The [new concentration bound](GraphAlgorithms/Banked/LogarithmicSplit.lean) justifies a square-logarithmic split count under the implemented pivot law.

The [finite trial law](GraphAlgorithms/Banked/IncidenceLaw.lean) weights each branch by its bin probability. A representative ticket can be chosen anywhere in each bin. [`trial_law`](GraphAlgorithms/Banked/IncidenceMeasured.lean) identifies all terminal statistics with the reference recurrence. `measured_steps` bounds the expected executed instructions and `measured_cap` bounds the probability of reaching a positive step limit by the displayed budget divided by that limit. The bound includes runs with large spectral error. These results use supplied exact reals. They do not charge for generating exact tickets from fair bits, bound total allocated storage, or supply a finite-precision guarantee.

[Regression proofs](GraphAlgorithms/Banked/IncidenceChecks.lean) cover stale entries, parallel copies, a loop, the empty graph, and a 37,195-step expectation bound for three vertices, two input edges and two copies. [The singleton solve](UniformCut/SampledChecks.lean) reaches relative accuracy $1/8$ in at most 1,502 steps for every tape and right-hand side.

## Phase C — simultaneous spectral accuracy with logarithmic replication

Let $k$ be a positive integer, $H_j=\sum_{i=1}^j 1/i$, and write $c(x)=\mathrm{clog}_2 x$ with $c(0)=0$. The [proved schedule](GraphAlgorithms/Banked/LogarithmicSplit.lean) is

$$
\ell=1+c(n)+c(k),\qquad r=1024\ell^2,\qquad M=(m+n)r.
$$

[Incidence.log_builder](GraphAlgorithms/Banked/LogarithmicSplit.lean) guarantees a good stored factor with probability at least $1-1/k$. [RAM.near_trial](UniformCut/NearLinearTrial.lean) gives a single event of probability at least $1-2/k$ on which every right-hand side and requested precision meets the relative error goal within the step budget. With $k=8$ the joint guarantee is 75%. Choosing $k$ polynomial in the input size gives a polynomially small failure bound for growing $k$.

### Why a trace exponential helps

Work in [energy coordinates](GraphAlgorithms/Banked/EnergyCoordinates.lean) for the original grounded input, so the shifted system has matrix $I$. Write $E$ for the accumulated error in these coordinates. Set $\Phi(A)=\sum_i e^{\lambda_i(A)}$ for a symmetric matrix $A$. Lean works directly with real eigenvalues. The exact factor used to choose the coordinates and the spectral calculations are only in the proof.

1. [The local bound](GraphAlgorithms/Banked/TraceExponential.lean) compares the eigenbases of $A$ and $A+X$. For symmetric $X$ with $\|X\|\le 1/2$, it proves $\Phi(A+X)\le\sum_i e^{\lambda_i(A)}(1+u_i^\top X u_i+4\|Xu_i\|^2)$ for orthonormal eigenvectors $u_i$ of $A$. The two matrices can have different eigenvectors.
2. [The leverage invariant](GraphAlgorithms/Banked/Leverage.lean) ensures every sampled edge matrix $Z$ satisfies $0\preceq Z\preceq I/r$. Let $\mu$ be its conditional mean. For $1\le |s|$ and $16s^2\le r$, [edge_mgf](GraphAlgorithms/Banked/EdgeExponential.lean) applies the local inequality to $X=sZ-(s+1/4)\mu$. The negative drift $-\mu/4$ pays for the quadratic term. [Resampling one coordinate](GraphAlgorithms/Banked/BatchExponential.lean) proves the result for the product of all draws, including an empty batch.
3. For an eligible pivot $i$, the [expected fill](GraphAlgorithms/Banked/FillMatrix.lean) is bounded by the energy of its star. Before threshold crossing the live graph has energy at most twice the original. With $j$ eligible pivots, summing the stars counts each live edge at most twice. [uniform_mgf](GraphAlgorithms/Banked/PivotExponential.lean) bounds the conditional growth factor by $1+3/j$.
4. The [two-sided barrier](GraphAlgorithms/Banked/ExponentialBarrier.lean) is $\Phi(sE)+\Phi(-sE)$. It begins at $2n$ and is at least $e^{s/2}$ if the relative spectral bound fails. [Stopped induction](GraphAlgorithms/Banked/StoppedElimination.lean) charges the full remaining failure probability at the first unsafe prefix. The RAM program continues unchanged. Multiplying the growth factors yields, for $s\ge1$ and $16s^2\le r$,

$$
\Pr[\exists x,\ |x^\top E x|>\tfrac12\|x\|^2]\le 2n\exp(3H_n-s/2).
$$

Taking $s=8\ell$ makes the right-hand side at most $1/k$. The dimension now enters the copy count through a logarithm.

### Work on the same random tape

Every pivot sees at most $M$ incident copies. Their conditional average is at most $2M/j$. [draws_mgf](GraphAlgorithms/Banked/DrawTail.lean) uses these two facts to bound the exponential moment of total draws scaled by $2(M+1)$. With probability at least $1-1/k$ the draw count is at most $q=8(M+1)\ell$. This holds even when intermediate degrees depend on all earlier choices.

Use the setup formula above with the expected draw term $2M(1+c(n))$ replaced by $q$, then add the query budget for $q$ operations. This is `solveLimit`. A union bound combines the two failure events without an independence assumption. The [checked program](UniformCut/NearLinearTrial.lean) adds $30+32n+40m$ steps for residual verification. [checkedLimit_le and near_bigO](UniformCut/NearLinearWork.lean) simplify this to

$$
O((m+n+1)h^3(h+p)),\qquad h=1+c(m+n)+c(k).
$$

[expected_near](UniformCut/NearLinearWork.lean) gives the same order for the expected number of executed steps, including rejected runs. When $p=O(h)$ the bound is $O((m+n+1)h^4)$. One logarithm comes from the implemented binary searches. An over-budget run can still finish late.

[rate_trial and walk_trial](UniformCut/PaperSolve.lean) specialize the acceptance theorem to the paper's precision $p(92+j)$ for the rate and stopped-walk systems on loop-free graphs with $n\ge2$ and $0<m\le n^2$. They assume the respective diagonal and weight bounds and $p\ge\mathrm{Work.bits}(n)$. The rate test covers right-hand sides of norm at most one. The walk test covers norm at most $2^{pj}$ and residual threshold $2^{-48p}$.

The constants matter for small inputs. [Regression checks](UniformCut/NearLinearChecks.lean) give 409,600 copies at $n=65{,}536$, $k=8$, compared with 71,304,256 for the earlier schedule. On the three-vertex path the new schedule uses 36,864 copies, while the direct second-moment calculation below needs only 352.

## An alternative second-moment bound

For $r>0$ and $H_n=\sum_{j=1}^n 1/j$, [spectral_failure](GraphAlgorithms/Banked/EliminationVariance.lean) proves

$$
\Pr\!\left[\exists x,\ |x^\top E x|>\tfrac12 x^\top A x\right]
\le \frac{8nH_n}{r}.
$$

The statement uses the observable factor identity via `accurate_iff`. One event controls every right-hand side, including one chosen after seeing the factor. Here is where the dimension enters the proof.

1. [Leverage](GraphAlgorithms/Banked/Leverage.lean) compares a single edge's energy with the original grounded graph. Initially every copy contributes at most $1/r$ of the total energy for any potential. Clipping at the pivot proves that joining two incident copies preserves this bound. Induction covers every new sample.
2. [Energy coordinates](GraphAlgorithms/Banked/EnergyCoordinates.lean) normalize the shifted input to the identity. The proof uses an exact factor to establish these coordinates. The sampled program never computes them. Let $P$ be the squared Frobenius norm of the accumulated error in these coordinates and $S$ the trace of the current graph in the same coordinates.
3. [Batch independence](GraphAlgorithms/Banked/BatchVariance.lean) cancels the cross terms of distinct centered samples. The [conditional second moment](GraphAlgorithms/Banked/MatrixVariance.lean) charges the increase of $rP$ to the trace of the pivot star. With $j$ eligible vertices its average is at most $2S/j$, since each edge is counted at most twice. The [expected trace](GraphAlgorithms/Banked/TraceBudget.lean) cannot increase.
4. Consequently $rP+2H_j S$ cannot increase in conditional expectation. It starts at $2H_n n$. At termination $P\le 1/4$ implies the required bound in every direction by Cauchy–Schwarz. Charging failure by $4P$ gives the displayed probability.

### One prescribed direction

For any $x$ with $x^\top A x>0$ chosen before sampling and $\epsilon>0$, [directional_failure](GraphAlgorithms/Banked/DirectionalTrial.lean) proves

$$
\Pr\!\left[\exists y,\ (x^\top E y)^2 >
 \epsilon^2 (x^\top A x)(y^\top A y)\right]\le \frac{2H_n}{r\epsilon^2}.
$$

The [same variance proof](GraphAlgorithms/Banked/EliminationVariance.lean) can start with a single probe of energy $x^\top A x$. This removes the dimension factor. For $\epsilon=1/2$, `Incidence.directional_trial` needs only $8k(1+h(n))$ copies to get failure at most $1/k$. The second direction $y$ may depend on the sampled factor. The first direction $x$ must be fixed, so the solver cannot yet use this smaller count for the full spectral guarantee.

### Joint solve and work bound

[RAM.mean_bill](UniformCut/SampledTrial.lean) adds the setup bound to the query cost at $q=2M(1+h(n))$. Call the result $F$. For any $T>0$ the probability of a bad solve or a bill over $T$ is at most $8nH_n/r+F/T$. This uses no independence between work and error. The program has a probabilistic step bound and can run past $T$. Enforcing a timeout is a separate task.

For $k>0$, choose $r=8k(n+1)(1+h(n))$ and $T=kF$. Failure is at most $2/k$. For example, $k=8$ guarantees at least 75% success. With fixed $k$, $n>0$ and polynomially many edges, substituting this split count gives $O((m+n)n\log^3(2+n))$ expected setup steps. The factor $n$ comes from the initial trace. This can still give smaller concrete bounds on tiny inputs.

### Checking the answer

[checkResidual](UniformCut/CheckResidual.lean) recomputes $Ay-b$ in scalar bank 7, puts its squared length in scalar cell $(27,0)$ and compares with the square of the supplied threshold in scalar cell $(28,0)$. Natural cell $(27,0)$ is 1 exactly when the test passes, including equality. The solver preserves the data needed by the test. [verdict](UniformCut/CheckedTrial.lean) holds on every tape. For a loop-free graph with shifts at least one, [accepted_error](UniformCut/CheckedTrial.lean) also certifies Euclidean solution error at most $\tau$ on every accepting run with $\tau\ge 0$. For loop-free graphs, $\|b\|_2\le C$ and $2^{-p}$ at most [SDD.tolerance](UniformCut/SDD.lean), the same success event covers acceptance within $T+30+32n+40m$ steps.

The framework's [checkedImplementation](UniformCut/CheckedAlgorithm.lean) is a `Realization` from a sampled problem and threshold to a vector and a Boolean. Its time bound depends on the draw count for that tape. [expected_checked](UniformCut/CheckedTrial.lean) bounds the mean number of executed instructions by $F+30+32n+40m$ for every valid encoding, including rejected runs. [raw_query](GraphAlgorithms/Banked/RawQuery.lean) proves the loop counts without a factor-quality assumption, even when the machine's total real division encounters a zero pivot. The accept bit can be used on those runs. The relative accuracy guarantee still depends on the spectral event.

The [three-vertex path regression](UniformCut/TrialChecks.lean) uses unit shifts, $C=1$, $\tau=1/8$ and $p=9$. Since $8nH_n=44$, $r=352$ gives a spectral failure bound of $1/8$. The allowance is 29,999,394 steps. Eight times that plus 206 for the verifier gives 239,995,358 steps at joint failure probability at most $1/4$. The step count is a conservative upper bound.

## How the iterative query works

[`SparseFactor.Factor`](MatrixAlgorithms/SparseFactor.lean) stores a list of updates $v_i\gets v_i+a v_j$ for distinct indices, and a positive diagonal $D$. Write $B$ for the forward list's linear action. Reading the list backward and exchanging source and destination gives $B^\top$. The stored factor represents $H=B^{-1}DB^{-\top}$. The proof checks the inequalities $A\preceq H\preceq 3A$ in coordinates $x=B^\top u$, so the algorithm never has to materialize these matrices.

[Shifted Laplacian identities](GraphAlgorithms/SparseFactor.lean) supply symmetry, energy and the degree-domination certificate. The [Frontier passes](MatrixAlgorithms/FactorPass.lean) use three arrays for the destination indices, source indices and weights. Forward edits cost at most $16q+3$ instructions. Transposed edits cost at most $18q+3$, including two checked subtractions for each reverse index. Each source read sees all earlier changes. The arrays precede the vector and survive both passes.

Starting with $y=0$, a step computes

$$
r=Ay-b,\qquad y\gets y-B^\top D^{-1}Br .
$$

Completing squares gives a factor of at most $2/3$ in squared energy error per step. Since $(2/3)^4\le 1/4$, four steps per requested bit suffice. [`sparse_precision`](UniformCut/SparseSolve.lean) specializes the theorem to [`Conditioning.solverBits`](UniformCut/Precision.lean). The standalone variant uses the empty list and $D_{ii}=d_i+2\deg_w(i)$. The upper bound $L_w\preceq 2\operatorname{diag}(\deg_w)$ proves the required inequalities when $\deg_w(i)\le d_i$.

For an explicit coordinate matrix with z entries, [the Frontier implementation](MatrixAlgorithms/FactorWork.lean) takes the initial vector, right side, matrix, rate, iteration count and raw factor. It uses at most $23+k(45n+16z+34q+68)$ instructions through halt. The same program handles zero pivots. The accuracy theorem assumes a positive factor satisfying `Good`, symmetry, zero initial iterate, rate one and $k=4p$. These are conditions on the supplied data. Constructing the factor and converting a graph to a matrix would require separate work.

The [Frontier graph query](GraphAlgorithms/SparseQuery.lean) reads three edge arrays, shifts, RHS, precision and a packed factor with three edit arrays and a pivot vector. It applies the shifted Laplacian directly. The [standalone solver](GraphAlgorithms/LocalSolve.lean) constructs the degree factor itself. Both budgets above include setup, zero initialization, output and halt. The answer starts at the address in register 17. Execution tolerates zero pivots. Accuracy requires a good factor, which the standalone proof derives from the degree bound. The sampled trials below still use the banked query and its separate budget.

## Why approximate elimination

Kyng and Sachdeva's algorithm randomly orders the vertices and replaces the clique created at each elimination with a sparse random sample. For connected positive-weight Laplacians their theorem gives a factor with expected construction time and expected size $O(m\log^3 n)$ for constant relative accuracy, and a spectral guarantee with high probability. [Kyng and Sachdeva, Theorems 1.1 and 3.1 and Algorithm 2](https://arxiv.org/pdf/1605.02353#page=5)

Their half-to-three-halves guarantee matches the query after doubling the pivot weights, as proved by `SparseFactor.doubled_good`. A positive diagonal can be represented by adding a grounded vertex with one edge of weight $d_i$ to each vertex. This gives $n+1$ vertices and $m+n$ edges before dropping zero weights and loops. [Kelner, Orecchia, Sidford and Zhu, Appendix A](https://arxiv.org/pdf/1301.6628#page=31)

The alternative KOSZ solver has a simple cycle update and scalar expected-progress proof. Its runtime also needs low-stretch tree construction and efficient path updates. Approximate elimination fits our existing sparse passes and repeated queries, at the cost of a more difficult matrix concentration proof. [KOSZ, Algorithm 1 and Sections 4–6](https://arxiv.org/pdf/1301.6628#page=8)

## Next proof obligations

1. **Random inputs.** Supply fresh tickets conditionally on the prior history of each requested solve. A finite-bit implementation would also need a precision analysis for the sampler.
2. **Integration.** Enforce a step cap, retry on timeout or rejection, and compose the [checked trial](UniformCut/NearLinearTrial.lean) with the adaptive trace and [controller](UniformCut/VerifySolve.lean).

### Background on matrix concentration

Tropp presents a streamlined matrix martingale argument. A corrector is a matrix term subtracted in a trace-exponential potential so its conditional expectation does not increase. First combine the conditionally independent draws at a fixed pivot, then average over the pivot choice. The bounds compose across steps. [Lecture 7, Propositions 7.10–7.12](https://tropp.caltech.edu/notes/Tro19-Matrix-Concentration-LN-corr.pdf#page=88)

The [formal proof](GraphAlgorithms/Banked/StoppedElimination.lean) implements the stopping argument for the grounded pivot law, using the local two-eigenbasis inequality above. For background on the stopped matrix analysis see [Lecture 8, Theorem 8.5 and §8.5](https://tropp.caltech.edu/notes/Tro19-Matrix-Concentration-LN-corr.pdf#page=102)

To check the implementation from the Nix shell, run

```sh
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean RealRAM
lake env lean --run Replay.lean UniformCut
```

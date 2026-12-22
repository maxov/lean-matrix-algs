> Historical snapshot of the [previous tree](https://github.com/maxov/lean-matrix-algs/tree/4409e45e2195b0afd468d183dabf687f663388e4). See the current [reading guide](../NAVIGATION.md).

# Sparse Laplacian and shifted solvers

## Ordinary Laplacians with generated randomness

Use [Stream.connected](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Discrete/Public.lean)
for zero-sum demand on a connected graph, or `solve_words` and
`solve_bits` for error relative to every exact solution.
The [discrete randomness guide](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/DISCRETE_RANDOMNESS.md)
gives the assumptions and proofs of expected and high-probability costs.
Generation, sampling, construction, refinement and halt are charged.
For relative energy tolerance ε > 0, let p = ⌈log₂ ⌈1/ε⌉⌉.
The joint failure bound is 4/k. For k polynomial in n the word model
costs O(m log³ n (1+p)). For polynomially many edges the fair-bit model
costs O(m log⁴ n + pm log³ n).

## Ordinary Laplacians with supplied tickets

For a connected graph and zero-sum demand, start with
[`Radix.paper_solve`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Radix/Connected.lean).
It proves a relative energy error bound against the centered exact solution.
For any consistent demand, including on disconnected graphs,
[`Radix.cubic_solve`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Radix/Solve.lean)
compares the answer with every exact solution. Both the expected cost
and the joint accuracy and runtime guarantee include construction,
refinement and halt.

For precision $p$ and confidence parameter $k>0$, set
$\ell=1+\mathrm{clog}_2 n+\mathrm{clog}_2 k$ and $r=1024\ell^2$.
The two programs use the same law of exact tickets in $[0,1)$.

| Edge ticket supplied to the RAM | Expected steps and joint step threshold | Probability of error above $2^{-p}$ or excessive work |
|---|---|---|
| [Word and fractional part of $(m+n)r$ times the ticket](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Radix/Input.lean) | $5000000(m+n+1)\ell^3(1+p)$ | At most $3/k$ |
| [One field element](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Laplacian/Solve.lean) | $16000000(m+n+1)h^3(h+p)$ with $h=1+\mathrm{clog}_2(m+n)+\mathrm{clog}_2 k$ | At most $2/k$ |

The radix form permits constant-time uniform bucket selection without
a field-to-word floor instruction. The RAM builds a table for each live
star and checks the last interval of a bucket before scanning from its
first interval. [The scan estimate](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Incidence/ScanTail.lean)
bounds the sum of these costs across all pivots. The supplier chooses
the encoding. No conversion from a single-field array is included in
the radix bound.

For a standalone factor with tolerance $0<\epsilon\le1/2$, use
[`Radix.paper_factor`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Radix/Paper.lean).
The [verification inventory](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/KYNG_SACHDEVA.md) maps the paper to
the public Lean theorems and lists the computational assumptions.

## Shifted systems for uniform cut

The two systems in the cut algorithm have the form $A=\operatorname{diag}(d)+L_w$ with $d_i>0$. A stopped walk uses $d_i=1$ and a rate update uses $d_i=1/h_i$. The output should satisfy

$$
\lVert y-x\rVert_A \le 2^{-p}\lVert x\rVert_A,\qquad Ax=b.
$$

This is [`UniformCut.SDD.Approx`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/UniformCut/Solver/SDD.lean). The exact [`Electrical.ShiftedSolver`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Electrical/ShiftedSolver.lean) has a different contract. Its equalities cannot be used directly for approximate answers.

## Solver guarantees

| Input | Verified result | Frontier budget through halt |
| --- | --- | --- |
| Weighted edge list, positive shifts with $d_i\ge\deg_w(i)$, RHS and precision $p$ | [`RAM.dominant_solve`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/Sparse.lean) computes its own diagonal preconditioner and returns an approximate answer. | $19n+22m+84+4p(58n+38m+77)$ |
| General positive shifts plus a good factor with $q$ elimination operations | [`RAM.sparse_query`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/Sparse.lean) returns an approximate answer and preserves the factor for future queries. | $4n+39+4p(58n+38m+34q+77)$ |
| Any successful factor builder with a size bound and RAM cost $T$ | [`RAM.build_and_query`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/Sparse.lean) composes the builder and the query. | $T$ plus the query budget, with one halt for the combined program |
| Edge list, positive shifts, RHS, precision and supplied exact-real tickets with the logarithmic split schedule below | [RAM.near_trial](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/NearLinearTrial.lean) gives relative accuracy $2^{-p}$ and a joint step bound with probability at least $1-2/k$. | $O((m+n+1)h^3(h+p))$ with $h=1+\mathrm{clog}_2(m+n)+\mathrm{clog}_2 k$. [The expected bound](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/NearLinearWork.lean) includes verification. |
| Edge list, positive shifts, RHS, precision, split count and exact-real tickets | [RAM.solve_failure](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/SampledTrial.lean) bounds the chance of missing accuracy or exceeding $T>0$ steps by $8nH_n/r+\mathrm{allowance}/T$. | [Expected setup bound](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Measured.lean) plus the query budget at the expected draw bound gives the allowance. |
| Same inputs on a loop-free graph with a norm bound and sufficient precision for threshold $\tau$ | Both [RAM.checked_near_trial](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/NearLinearTrial.lean) and [RAM.checked_trial](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/CheckedTrial.lean) include an accept bit for the raw residual. | Add $66+27n+38m$ steps. |
| Edge list, any positive shifts and RHS | [`RAM.Exact.sdd_solve`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/Exact.lean) builds a factor and solves exactly. | $117+63n+75n^2+24n^3+62m$ including halt |
| Same inputs with zero shifts and consistent RHS | [`RAM.Exact.lap_solve`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/Exact.lean) returns a solution even for disconnected graphs. | Same bound |

Here `RAM` abbreviates `UniformCut.RAM`. The first row is a standalone solver. Its runtime is nearly linear for logarithmic precision. The second row is nearly linear when $p$ is polylogarithmic and $q$ is nearly linear in $m+n$. The sampled solver handles arbitrary positive shifts in nearly linear work at logarithmic precision and polynomial inverse failure probability. This result uses the finite law of exact-real tickets described below.

The [tests](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/UniformCut/Sparse.lean) prove accuracy $1/8$ for every right-hand side on two small graphs. The four-vertex path with shift two meets the first condition. The three-vertex path with unit shift violates it at the middle vertex. For that case Lean verifies a supplied two-operation factor by an exact quadratic-form identity. Its second operation reads a value written by the first.

## Deterministic elimination

For a pivot $k$ with diagonal $a>0$, the [Schur update](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Schur/Basic.lean) adds $w_{ik}w_{kj}/a$ to each remaining edge $ij$. The eliminated row and column become zero. [`graph_after_pivot`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Schur/Graph.lean) realizes the result as a graph Laplacian using all ordered pairs. The [factorization](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Schur/ExactFactor.lean) retains $a$ separately at coordinate $k$ and appends the [nonzero elimination operations](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Schur/Pivot.lean). For every prefix of any vertex order, Lean proves $BAB^\top=M$, where $B$ applies the operations so far and $M$ is the remaining system with past pivots on its diagonal. Once every vertex has appeared, $M$ is diagonal.

A zero pivot implies an isolated row. For $Lx=b$, [`solve_iff`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Schur/ExactFactor.lean) requires the entries of $Bb$ at zero pivots to vanish. The RAM theorem assumes $\exists x,\ Lx=b$ and returns a solution without prescribing additive constants. [The builder](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Schur/Machine/Finish.lean) stores one in each zero pivot slot, which leaves the solution unchanged on consistent inputs. Frontier faults on division by zero. The [column scan](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Schur/Machine/Write.lean) tests the pivot and writes a zero multiplier without dividing in that branch.

The [Frontier program](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Schur/Machine/Work.lean) reads three edge arrays, a shift vector and a right-hand side. It eliminates vertices in natural order. Setup assembles the matrix, [records operations](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Schur/Machine/Edits.lean), [updates all $n^2$ entries per pivot](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Schur/Machine/Row.lean) and [compacts the result](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/COO/Compact.lean). For $q\le n^2$ edits its budget is $79+43n+27n^2+24n^3+14q+62m$. An [exact query](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Schur/Machine/Call.lean) takes at most $37+20n+34q$ instructions and preserves the factor. Register 16 points to the length-prefixed answer. The uniform search theorem uses logarithmic word width with constant 9.

The [regression proofs](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/UniformCut/Exact.lean) cover a middle pivot producing conductance $1/2$, a split edge with unequal weights, automatic setup on the unit-shift chain, the four path voltages $(6,5,2,1)/7$, a disconnected singular system and the empty graph.

## From sampled pivots to a factor

[`sampled_schur`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Schur/Clique.lean) connects [the finite expectation calculation](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Clique/Sample.lean) to the actual pivot. Given the positive incident edge copies of an ungrounded pivot, removing its star and inserting the sampled clique gives the Schur energy in expectation for every vector. Parallel copies can have different weights.

[`Trace.energy`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Schur/Error.lean) allows each step to add an error matrix supported on the remaining vertices. Write $E$ for their sum in the original coordinates. At the end the factor diagonal satisfies $D=B(A+E)B^\top$. The probability proof therefore has one target,

$$
\forall x,\qquad |x^\top E x|\le \tfrac12 x^\top A x.
$$

For positive shifts, `Trace.preconditioner` proves this condition implies positive pivots and a `Good` factor after doubling $D$. [Grounding](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Schur/Ground.lean) adds vertex 0 and $n$ shift edges. Deleting its row and column recovers the shifted system. `grounded_preconditioner` transfers the bound when the pivot sequence leaves ground in place. The implemented pool is uniform over the remaining non-ground vertices. The variance proof below uses exactly that pivot law.

## Randomized sparse elimination

[`Elim.setup`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Elimination/SampledFactor.lean) adds the ground and [splits positive edges](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Elimination/Multiedges.lean) into $r>0$ equal copies. Zero weights disappear. The initial Laplacian is unchanged. [`Elim.run`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Elimination/Process.lean) evaluates a final statistic by finite expectations. At each step it chooses a uniform remaining vertex, then a fresh batch of pairs conditional on its incident list. Ground stays out of the pivot pool.

For $d$ incident non-loop copies, [`Elim.update`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Clique/Batch.lean) removes the star and inserts exactly $d$ sampled edges. Loops are inert and parallel copies remain distinct. A zero-degree pivot has one empty batch of probability one. [`Valid.next`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Elimination/SampledPivot.lean) verifies the elimination trace for every possible batch, and `update_mean` gives the expected Schur energy of the updated graph for every vector.

### What Lean counts

Let $k$ be the initial number of eligible vertices and $M$ an upper bound on copies after splitting. Use $M=mr$ for a plain graph or $M=(m+n)r$ for a shifted system. Each update keeps the length of the mathematical edge list unchanged, counting inert loops. The physical rows also contain stale entries. With $j$ vertices left, the sum of their incident counts is at most $2M$. A uniform pivot therefore has conditional expected degree at most $2M/j$. Summing proves

$$
\mathbb E[\text{draws}],\quad \mathbb E[\text{factor edits}]
\ \le\ 2M(1+\lceil\log_2 k\rceil).
$$

Lean uses `Nat.clog 2`, including zero for an empty pool. The [projected factor](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Elimination/SampledFactor.lean) drops operations on ground. [`UniformCut.RAM.sampled_query`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/Sampled.lean) proves the existing query contract once the accumulated error satisfies `Small` and the factor is stored.

### Measured sampling programs

The sampling kernels run on Frontier's algebraic real RAM. Both use [bisection](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Core/Bisection.lean) with checked word arithmetic. The loop stops when its endpoints coincide. It needs no supplied search depth.

| Kernel | Instruction bound | Input and output |
| --- | --- | --- |
| [Pool.Machine.measured](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Elimination/PivotDraw.lean) | $13+10\lceil\log_2 j\rceil$ | For $j>0$, select one slot, return its vertex, copy the last label into the slot and decrement the size. |
| [Clique.measured](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Clique/BatchRun.lean) | $21+d(87+62\lceil\log_2 d\rceil)$ | Scan the $d$ weights, bisect cumulative weights and the uniform grid, then emit both endpoints with conductance $w_iw_j/(w_i+w_j)$. |

The pivot kernel takes the pool size in register 2, the label pointer in 4 and the ticket in 13. It returns the chosen label in 8. The [standalone batch program](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Clique/Work.lean) reads four length-prefixed lists of weights, weighted tickets, uniform tickets and endpoint labels. It reuses the index lists for the two output endpoint arrays and returns the three coordinate arrays at the pointer in register 5. Setup and halt add 11 instructions to the kernel bound. For $d>0$, the tighter kernel bound is $28+d(59+20\lceil\log_2 d\rceil)$.

Each ticket is an independent exact real in $[0,1)$. [Quantile.Machine.law](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Quantile/Law.lean) proves that each joint output event has its product mass, including when $d=0$. [from_tapes](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Elimination/SamplingWork.lean) connects both measured output laws to the finite recurrence. [Regression proofs](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Graph/Sampling.lean) cover unequal weights, equality at both kinds of cumulative boundaries, a prescribed pair of edges with mass $3/64$ and the exact 12-instruction empty kernel.

[`expected_charge` and `cap`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Elimination/SamplingWork.lean) bound the expected sum of the two kernel budgets and the probability of exceeding a chosen limit. This estimate uses a conservative pivot charge. The complete builder below uses the tighter measured charge. Writing $h(x)=\mathrm{clog}_2(x)$, the expected sum is at most

$$
k(37+37h(k))+21k+(87+62h(M))\,2M(1+h(k)).
$$

### Complete construction on the RAM

[`Machine.builder_spec`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Builder.lean) starts with the three graph arrays, shifts, right-hand side, precision, split count and a [flat ticket vector](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Setup/Input.lean). It preserves the system and replaces the area after it with a [packed factor](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Output/Results.lean). Register 7 points to that factor. Bad tapes can produce zero pivots. The relative error event certifies positive pivots and the factor inequalities.

* [Grounding and splitting](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Setup/Ground.lean) append two directed records for each positive non-loop copy. [The memory layout](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Setup/Layout.lean) separates the pool, deletion flags, append-only rows, live buffers, edit arrays, diagonal and scratch. Each row reserves room for $(n+1)M$ records. Only initialized prefixes are read.
* [Pivot scans](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Incidence/Rows/Scan.lean) skip deleted neighbors and compact the live row. [One round](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Step/Round.lean) charges 19 instructions per historical entry in addition to costs for live entries. With $D$ total pair draws the scans encounter at most $2(M+D)$ historical entries. [The loop potential](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Step/Loop.lean) accounts for inserts and stale entries.
* [Ticket loading](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Step/Feed.lean) uses $n+1$ pivot tickets and two arrays of $(n+1)M$ exact reals. The pivots use n tickets and each draw uses two. The budget covers locating and copying the live prefixes. The bound assumes the arrays are supplied.
* [Factor emission](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Step/Column.lean) skips ground. [The action identities](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Incidence/Column.lean) show that keeping parallel contributions separate has the same effect as the combined column in both directions. [Final packing](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Output/Finish.lean) produces the layout required by the query.

Write $h(x)=\mathrm{clog}_2(x)$. With $I=67+18n+(m+n)(17+27r)$, [the path bound](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Cost.lean) for construction before halt is

$$
F_0+(196+62h(M))D,\qquad F_0=I+38M+n(101+10h(n))+55.
$$

The bound includes factor packing. Add one for a standalone halt. Substituting $2M(1+h(n))$ for $D$ gives [the expected setup bound](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Measured.lean), of order $O(1+n\log(2+n)+M\log(2+n)\log(2+M))$. The first logarithm comes from averaging pivot degrees. The second pays for the cumulative-weight searches.

[`trial_law`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Incidence/Law.lean) equates terminal statistics with the finite reference recurrence. Each bin uses its probability mass and any representative in the bin. `Machine.measured` bounds the expected executed instructions through halt, including paths with large spectral error. For any positive step limit it bounds the probability of reaching the limit by the mean bound divided by the limit. This gives no finite-bit ticket generator or finite-precision error bound.

On every tape, $D\le nM$. [`Machine.work`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Cost.lean) gives a uniform search theorem with time at most $600U(1+h(U))$ through halt where $U=(n+1)M+n+m+r+1$. The word bound accommodates the reserved address space, which can be much larger than the number of visited cells. The precision word must fit like every other part of the input. The [solver and checked solver](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Solve/Work.lean) use $(p+1)U$ as their size.

[Row checks](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Graph/Row.lean) cover stale entries, parallel copies and a loop. [Builder checks](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Graph/Builder.lean) include the empty graph and a 27,915-step expected bound for three vertices, two input edges and two copies. [The singleton solve](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/UniformCut/Sampled.lean) reaches relative accuracy $1/8$ in at most 2,182 steps for every tape and right-hand side.

## Simultaneous spectral accuracy with logarithmic replication

Let $k$ be a positive integer, $H_j=\sum_{i=1}^j 1/i$, and write $c(x)=\mathrm{clog}_2 x$ with $c(0)=0$. The [proved schedule](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Elimination/LogarithmicSplit.lean) is

$$
\ell=1+c(n)+c(k),\qquad r=1024\ell^2,\qquad M=(m+n)r.
$$

[Machine.log_builder](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Certified.lean) guarantees a good stored factor with probability at least $1-1/k$. [RAM.near_trial](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/NearLinearTrial.lean) gives a single event of probability at least $1-2/k$ on which every right-hand side and requested precision meets the relative error goal within the step budget. With $k=8$ the joint guarantee is 75%. Choosing $k$ polynomial in the input size gives a polynomially small failure bound for growing $k$.

### Why a trace exponential helps

Work in [energy coordinates](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/EnergyCoordinates.lean) for the original grounded input, so the shifted system has matrix $I$. Write $E$ for the accumulated error in these coordinates. Set $\Phi(A)=\sum_i e^{\lambda_i(A)}$ for a symmetric matrix $A$. Lean works directly with real eigenvalues. The exact factor used to choose the coordinates and the spectral calculations are only in the proof.

1. [The local bound](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/TraceExponential.lean) compares the eigenbases of $A$ and $A+X$. For symmetric $X$ with $\|X\|\le 1/2$, it proves $\Phi(A+X)\le\sum_i e^{\lambda_i(A)}(1+u_i^\top X u_i+4\|Xu_i\|^2)$ for orthonormal eigenvectors $u_i$ of $A$. The two matrices can have different eigenvectors.
2. [The leverage invariant](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Elimination/Leverage.lean) ensures every sampled edge matrix $Z$ satisfies $0\preceq Z\preceq I/r$. Let $\mu$ be its conditional mean. For $1\le |s|$ and $16s^2\le r$, [edge_mgf](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/EdgeExponential.lean) applies the local inequality to $X=sZ-(s+1/4)\mu$. The negative drift $-\mu/4$ pays for the quadratic term. [Resampling one coordinate](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/BatchExponential.lean) proves the result for the product of all draws, including an empty batch.
3. For an eligible pivot $i$, the [expected fill](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/FillMatrix.lean) is bounded by the energy of its star. Before threshold crossing the live graph has energy at most twice the original. With $j$ eligible pivots, summing the stars counts each live edge at most twice. [uniform_mgf](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/PivotExponential.lean) bounds the conditional growth factor by $1+3/j$.
4. The [two-sided barrier](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/ExponentialBarrier.lean) is $\Phi(sE)+\Phi(-sE)$. It begins at $2n$ and is at least $e^{s/2}$ if the relative spectral bound fails. [Stopped induction](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/StoppedElimination.lean) charges the full remaining failure probability at the first unsafe prefix. The RAM program continues unchanged. Multiplying the growth factors yields, for $s\ge1$ and $16s^2\le r$,

$$
\Pr[\exists x,\ |x^\top E x|>\tfrac12\|x\|^2]\le 2n\exp(3H_n-s/2).
$$

Taking $s=8\ell$ makes the right-hand side at most $1/k$. The dimension now enters the copy count through a logarithm.

### Work on the same random tape

Every pivot sees at most $M$ incident copies. Their conditional average is at most $2M/j$. [draws_mgf](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Elimination/DrawTail.lean) uses these two facts to bound the exponential moment of total draws scaled by $2(M+1)$. With probability at least $1-1/k$ the draw count is at most $q=8(M+1)\ell$. This holds even when intermediate degrees depend on all earlier choices.

Use the setup formula above with the expected draw term $2M(1+c(n))$ replaced by $q$, then add the query budget for $q$ operations. This is `solveLimit`. A union bound combines the two failure events without an independence assumption. The [checked program](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/NearLinearTrial.lean) adds $66+27n+38m$ steps for residual verification. [checkedLimit_le and near_bigO](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/NearLinearWork.lean) simplify this to

$$
O((m+n+1)h^3(h+p)),\qquad h=1+c(m+n)+c(k).
$$

[expected_near](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/NearLinearWork.lean) gives the same order for the expected number of executed steps, including rejected runs. When $p=O(h)$ the bound is $O((m+n+1)h^4)$. One logarithm comes from the implemented binary searches. An over-budget run can still finish late.

[rate_trial and walk_trial](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/PaperSolve.lean) specialize the acceptance theorem to the paper's precision $p(92+j)$ for the rate and stopped-walk systems on loop-free graphs with $n\ge2$ and $0<m\le n^2$. They assume the respective diagonal and weight bounds and $p\ge\mathrm{Work.bits}(n)$. The rate test covers right-hand sides of norm at most one. The walk test covers norm at most $2^{pj}$ and residual threshold $2^{-48p}$.

The constants matter for small inputs. [Regression checks](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/UniformCut/NearLinear.lean) give 409,600 copies at $n=65{,}536$, $k=8$, compared with 71,304,256 for the earlier schedule. On the three-vertex path the new schedule uses 36,864 copies, while the direct second-moment calculation below needs only 352.

## An alternative second-moment bound

For $r>0$ and $H_n=\sum_{j=1}^n 1/j$, [spectral_failure](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/EliminationVariance.lean) proves

$$
\Pr\!\left[\exists x,\ |x^\top E x|>\tfrac12 x^\top A x\right]
\le \frac{8nH_n}{r}.
$$

The statement uses the observable factor identity via `accurate_iff`. One event controls every right-hand side, including one chosen after seeing the factor. Here is where the dimension enters the proof.

1. [Elimination.Leverage](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Elimination/Leverage.lean) compares a single edge's energy with the original grounded graph. Initially every copy contributes at most $1/r$ of the total energy for any potential. Clipping at the pivot proves that joining two incident copies preserves this bound. Induction covers every new sample.
2. [Energy coordinates](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/EnergyCoordinates.lean) normalize the shifted input to the identity. The proof uses an exact factor to establish these coordinates. The sampled program never computes them. Let $P$ be the squared Frobenius norm of the accumulated error in these coordinates and $S$ the trace of the current graph in the same coordinates.
3. [Batch independence](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/BatchVariance.lean) cancels the cross terms of distinct centered samples. The [conditional second moment](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/MatrixVariance.lean) charges the increase of $rP$ to the trace of the pivot star. With $j$ eligible vertices its average is at most $2S/j$, since each edge is counted at most twice. The [expected trace](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/TraceBudget.lean) cannot increase.
4. Consequently $rP+2H_j S$ cannot increase in conditional expectation. It starts at $2H_n n$. At termination $P\le 1/4$ implies the required bound in every direction by Cauchy–Schwarz. Charging failure by $4P$ gives the displayed probability.

### One prescribed direction

For any $x$ with $x^\top A x>0$ chosen before sampling and $\epsilon>0$, [directional_failure](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/DirectionalTrial.lean) proves

$$
\Pr\!\left[\exists y,\ (x^\top E y)^2 >
 \epsilon^2 (x^\top A x)(y^\top A y)\right]\le \frac{2H_n}{r\epsilon^2}.
$$

The [same variance proof](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/EliminationVariance.lean) can start with a single probe of energy $x^\top A x$. This removes the dimension factor. For $\epsilon=1/2$, `Incidence.directional_trial` needs only $8k(1+h(n))$ copies to get failure at most $1/k$. The second direction $y$ may depend on the sampled factor. The first direction $x$ must be fixed, so the solver cannot yet use this smaller count for the full spectral guarantee.

### Joint solve and work bound

[RAM.mean_bill](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/SampledTrial.lean) adds the setup bound to the query cost at $q=2M(1+h(n))$. Call the result $F$. For any $T>0$ the probability of a bad solve or a bill over $T$ is at most $8nH_n/r+F/T$. This uses no independence between work and error. The program has a probabilistic step bound and can run past $T$. Enforcing a timeout is a separate task.

For $k>0$, choose $r=8k(n+1)(1+h(n))$ and $T=kF$. Failure is at most $2/k$. For example, $k=8$ guarantees at least 75% success. With fixed $k$, $n>0$ and polynomially many edges, substituting this split count gives $O((m+n)n\log^3(2+n))$ expected setup steps. The factor $n$ comes from the initial trace. This can still give smaller concrete bounds on tiny inputs.

### Checking the answer

[The verifier](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Refinement/Residual.lean) recomputes $Ay$ from the stored graph and shifts and compares $\lVert Ay-b\rVert_2^2$ with $\tau^2$. It appends the Boolean to the length-prefixed answer and accepts equality. [`verdict`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/CheckedAlgorithm.lean) specifies the actual returned bit on every tape. For a loop-free graph with shifts at least one, [`accepted_error`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/CheckedTrial.lean) certifies Euclidean solution error at most $\tau$ on every accepting run with $\tau\ge0$.

[`checked_within`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/CheckedAlgorithm.lean) gives a uniform Frontier search bound. [The solver](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Solve/Run.lean) charges the actual draw budget and [an extra $66+27n+38m$](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/CheckResidual.lean) for locating the threshold and verifying the answer. [`expected_checked`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/CheckedTrial.lean) includes rejected runs. Even zero pivots are guarded, so a bad factor cannot cause a division fault. Relative accuracy still depends on the spectral event.

For a loop-free graph, $\|b\|_2\le C$ and $2^{-p}$ at most [`SDD.tolerance`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/UniformCut/Solver/SDD.lean), the same success event covers acceptance. The [three-vertex path](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/UniformCut/Trial.lean) uses unit shifts, $C=1$, $\tau=1/8$ and $p=9$. Since $8nH_n=44$, $r=352$ gives spectral failure at most $1/8$. The allowance is 22,323,967 steps. Eight times that plus 223 for verification gives 178,591,959 steps at joint failure probability at most $1/4$.

## How the iterative query works

[`SparseFactor.Factor`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Matrix/Factor/Basic.lean) stores a list of updates $v_i\gets v_i+a v_j$ for distinct indices, and a positive diagonal $D$. Write $B$ for the forward list's linear action. Reading the list backward and exchanging source and destination gives $B^\top$. The stored factor represents $H=B^{-1}DB^{-\top}$. The proof checks the inequalities $A\preceq H\preceq 3A$ in coordinates $x=B^\top u$, so the algorithm never has to materialize these matrices.

[Shifted Laplacian identities](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Refinement/SparseFactor.lean) supply symmetry, energy and the degree-domination certificate. The [Frontier passes](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/LinearSolvers/Factor/Pass.lean) use three arrays for the destination indices, source indices and weights. Forward edits cost at most $16q+3$ instructions. Transposed edits cost at most $18q+3$, including two checked subtractions for each reverse index. Each source read sees all earlier changes. The arrays precede the vector and survive both passes.

Starting with $y=0$, a step computes

$$
r=Ay-b,\qquad y\gets y-B^\top D^{-1}Br .
$$

Completing squares gives a factor of at most $2/3$ in squared energy error per step. Since $(2/3)^4\le 1/4$, four steps per requested bit suffice. [`sparse_precision`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/Sparse.lean) specializes the theorem to [`Conditioning.solverBits`](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/UniformCut/Rounding/Precision.lean). The standalone variant uses the empty list and $D_{ii}=d_i+2\deg_w(i)$. The upper bound $L_w\preceq 2\operatorname{diag}(\deg_w)$ proves the required inequalities when $\deg_w(i)\le d_i$.

For an explicit coordinate matrix with z entries, [the Frontier implementation](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/LinearSolvers/Factor/Work.lean) takes the initial vector, right side, matrix, rate, iteration count and raw factor. It uses at most $23+k(45n+16z+34q+68)$ instructions through halt. The same program handles zero pivots. The accuracy theorem assumes a positive factor satisfying `Good`, symmetry, zero initial iterate, rate one and $k=4p$. These are conditions on the supplied data. Constructing the factor and converting a graph to a matrix would require separate work.

The [Frontier graph query](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Refinement/SparseQuery.lean) reads three edge arrays, shifts, RHS, precision and a packed factor with three edit arrays and a pivot vector. It applies the shifted Laplacian directly. The [standalone solver](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Refinement/LocalSolve.lean) constructs the degree factor itself. Both budgets above include setup, zero initialization, output and halt. The answer starts at the address in register 17. Execution tolerates zero pivots. Accuracy requires a good factor, which the standalone proof derives from the degree bound. The sampled solver feeds its packed output directly to the same query.

## Why approximate elimination

Kyng and Sachdeva's algorithm randomly orders the vertices and replaces the clique created at each elimination with a sparse random sample. For connected positive-weight Laplacians their theorem gives a factor with expected construction time and expected size $O(m\log^3 n)$ for constant relative accuracy, and a spectral guarantee with high probability. [Kyng and Sachdeva, Theorems 1.1 and 3.1 and Algorithm 2](https://arxiv.org/pdf/1605.02353#page=5)

Their half-to-three-halves guarantee matches the query after doubling the pivot weights, as proved by `SparseFactor.doubled_good`. A positive diagonal can be represented by adding a grounded vertex with one edge of weight $d_i$ to each vertex. This gives $n+1$ vertices and $m+n$ edges before dropping zero weights and loops. [Kelner, Orecchia, Sidford and Zhu, Appendix A](https://arxiv.org/pdf/1301.6628#page=31)

The alternative KOSZ solver has a simple cycle update and scalar expected-progress proof. Its runtime also needs low-stretch tree construction and efficient path updates. Approximate elimination fits our existing sparse passes and repeated queries, at the cost of a more difficult matrix concentration proof. [KOSZ, Algorithm 1 and Sections 4–6](https://arxiv.org/pdf/1301.6628#page=8)

## Scope of the adaptive reduction

1. **Random inputs.** Supply fresh tickets conditionally on the prior history of each requested solve. A finite-bit implementation would also need a precision analysis for the sampler.
2. **Integration.** Enforce a step cap, retry on timeout or rejection, and compose the [checked trial](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/NearLinearTrial.lean) with the adaptive trace and [controller](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/UniformCut/Solver/VerifySolve.lean).

### Background on matrix concentration

Tropp presents a streamlined matrix martingale argument. A corrector is a matrix term subtracted in a trace-exponential potential so its conditional expectation does not increase. First combine the conditionally independent draws at a fixed pivot, then average over the pivot choice. The bounds compose across steps. [Lecture 7, Propositions 7.10–7.12](https://tropp.caltech.edu/notes/Tro19-Matrix-Concentration-LN-corr.pdf#page=88)

The [formal proof](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/StoppedElimination.lean) implements the stopping argument for the grounded pivot law, using the local two-eigenbasis inequality above. For background on the stopped matrix analysis see [Lecture 8, Theorem 8.5 and §8.5](https://tropp.caltech.edu/notes/Tro19-Matrix-Concentration-LN-corr.pdf#page=102)

To check the implementation from the Nix shell, run

```sh
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean GraphAlgorithms
lake env lean --run Replay.lean SparsestCut
```

# Nonuniform sparsest cut in Lean

Use `import Applications.Cut.Nonuniform.Relaxation.Theory.Graph` for the edge-list gap and `import Applications.Cut.Nonuniform.Reduction.Theory.EndToEnd` for the executable rational rounding algorithm. See the [topic index](../../../docs/TOPICS.md#sparsest-cut) for machine imports. The declarations use the `SC` namespace. [Tests.Cut.Nonuniform.Examples](../../../Tests/Cut/Nonuniform/Examples.lean) runs the sampler and sweep on small inputs.

For a pair of [weighted edge lists](../../../Algorithms/Graph/Basic/Theory.lean), apply `SC.graph_integrality_gap` to the capacity and demand edge lists. A single positive non-loop demand edge suffices. The denominator is the weight of the demand edges crossing the cut.

[Relaxation/Graph.lean](Relaxation/Theory/Graph.lean) uses the sparse matrix representation to sum parallel entries in their stored orientation. The theorem `SC.graph_cut_cost` identifies the ordered-pair cost with `GraphAlgorithms.Cut.capacity`. With a supplied membership vector, [`SC.graph_cut_work`](Score/Graph.lean) gives O(m + 1) on Frontier. For a subroutine call, `SC.graph_cut_spec` handles every side, including an empty or full side. It accepts a destination in register 11 and writes only that cell in at most $17m + 13$ instructions. This includes initializing two registers that are already zero on a fresh machine. The block leaves the pointer ready to return. A standalone halt adds one instruction.

The main proofs are [Relaxation.Gap](Relaxation/Theory/Gap.lean), [Embedding.Euclidean](Embedding/Theory/Euclidean.lean), [Rounding.Tape](Rounding/Theory/Tape.lean) and [Reduction.EndToEnd](Reduction/Theory/EndToEnd.lean). The gap proof needs no SDP solver. Use [Solver](Solver/) to compute the rational matrix from the two weight tables.

## From weights to an encoded cut

[Request.machine](Solver/Binary/Machine.lean) gives one probabilistic
multitape machine across all sizes. Its [input](Solver/Binary/Request.lean)
consists of two square rational tables on the same vertex set and a unary
confidence parameter t. It returns a list of rational zeroes and ones in
vertex order. With nonnegative weights and a positive off-diagonal demand,
the probability of a positive-demand cut of sparsity at most
$2K\sqrt{\ln n}\,\mathrm{SDP}$ is at least $1-2^{-t}$. Here
$K=2{,}415{,}919{,}104$. Failure includes a returned cut of zero demand.

[Point](Solver/Theory/Point.lean) removes the SDP witness assumption.
[Accuracy](Solver/Binary/Accuracy.lean) derives a sufficient height from
the computed matrix. The binary algorithm can compute the exact tape
length from the factor. The [sampler](../../../Computation/Bits/Sampling.lean)
charges the computation of the coin allocation, framing, fair bits, both
transfers and replay on the original input and tape. The native machine draws one fair bit for each live
transition. Its clock bounds all such draws, including ignored bits.
The budget counts only the bits used in the rounding distribution. At
t = 0 the success lower bound is zero. Time and workspace
are polynomial in the encoded length even on paths that fail. This bound
allows recomputing the point and factor during replay. The large worst-case
iteration counts limit practical use. See the [two-vertex regression](../../../Tests/Cut/Nonuniform/Machine.lean).

## Source map

[Elimination](Elimination/) · [Embedding](Embedding/) · [Reduction](Reduction/) · [Relaxation](Relaxation/) · [Rounding](Rounding/)

| Task | Where to look |
|---|---|
| Understand the bound | [Relaxation](Relaxation/Theory/) defines the optimization problem and the graph gap. [Embedding](Embedding/Theory/) supplies the metric estimates. [Rounding](Rounding/Theory/) proves the sampling and amplification laws. |
| Start with a rational point | [Reduction](Reduction/Theory/) assembles the executable algorithm. [Components](Components/) finds a free cut before solving. [Elimination](Elimination/Theory/) proves rational factorization and height bounds, and [Gram](Gram/) implements the factorization. |
| Build a score | [Projection](Projection/) implements sign projections. [Radius](Radius/) enumerates scales. [Digits](Digits/) and [Weight](Weight/) compute weights. [Grid](Grid/) and [Mesh](Mesh/) evaluate compressed averages. |
| Run trials and choose a cut | [Trial](Trial/) produces one row, [Score](Score/) selects a threshold, [Batch](Batch/) handles the entire table and [Supply](Supply/) includes the fair bits. Follow [Supply.Reduction](Supply/Reduction.lean) for the conditional result. |

[Mathematics](Theory.lean) · [Public root](../Nonuniform.lean) · [Tests](../../../Tests/Cut/Nonuniform/) · [Project index](../../../docs/TOPICS.md)

## Selecting a cut on the rational RAM

[SC.Scores.Component.work](Components/Work.lean) runs the free-cut search from the two weight matrices. The shared input format has zero trial rows. It returns the first qualifying component, or the all-zero vector exactly when `freeCut` returns `none`. Scratch space is one row plus the extra cell for the output length. [Components.Pass](Components/Theory/Pass.lean) proves that updating in place reaches the same component as synchronous expansion. The program stops at the first hit and takes at most $19n^4+18n^3+10n^2+38n+24$ instructions through halt.

[Scores.work](Score/Work.lean) takes two dimensions, the capacity and demand matrices, and one score row per trial. All three matrices are ordinary length-prefixed row-major arrays. The output is the selected cut's zero-one vector. For $m$ trials on $n$ vertices the program takes at most $21+12n+m(17+21n+18n^3)$ instructions through halt, including all loads and stores. It requires no sorting. It scans all ordered pairs for each observed score and divides only for strictly positive demand.

Within a trial the least threshold breaks ties. Across trials the earliest trial wins. If no trial has an eligible threshold the output is all zeros. [Tests.Cut.Nonuniform.Score](../../../Tests/Cut/Nonuniform/Score.lean) tests both tie rules, zero demand and empty dimensions.

[BatchRAM.work](Batch/Work.lean) verifies a single program for `fromBits`. Its input is the Gram matrix with vertex count and entry bit bound, followed by the trial count, the two weight matrices and the raw bit list. The other header words record lengths. It computes the factor, squared distances and ordered scales once, projects and scores each trial, then applies the same selection rule. [Tests.Cut.Nonuniform.Batch](../../../Tests/Cut/Nonuniform/Batch.lean) exercises a failed trial followed by a successful one, an unused bit suffix and an empty batch.

For a symmetric positive semidefinite Gram matrix with absolute numerators and denominators bounded by $2^b$, put $U=n+2\cdot\mathrm{minorBits}(n,b)+1+8b+30+m+k$, where $k$ is the supplied tape length. The program takes at most $2000(U+1)^6$ instructions through halt with word width `logWidth 11 U`. [BatchRAM.time](Batch/Run.lean) gives the more precise bound. [Elimination.BatchHeight](Elimination/Theory/BatchHeight.lean) and [Elimination.BatchScale](Elimination/Theory/BatchScale.lean) control the mesh and grid arithmetic using $b$. The bound is polynomial even for a grid with exponentially many positions.

[SC.Tapes.reduction](Supply/Reduction.lean) first checks for a free cut. If that search fails, the theorem assumes a rational solver point. For confidence parameter $t$, it uses $m=67{,}108{,}864\,t$ trials and $k=m\cdot\mathrm{bitBound}(n,b)$ fair bits. Frontier's randomized WordRAM generates the bits in at most $6k+7$ steps through halt, with at most $k$ one-bit queries. [Tapes.Certified](Supply/BatchTrial.lean) proves that the rational program halts on every generated tape and that its returned cut meets the original target with probability at least $1-2^{-t}$. It reads the raw words produced by the generator, with contiguous trials and an unused suffix. The component search, bit source and rounding are separately initialized calls. [Solver.RAM.reduction](Solver/Binary/RAM.lean) supplies the computed point and height, including the word widths and instruction bounds. These separate RAM estimates exclude the SDP solve and cross-machine transfers. The unified binary machine above charges its own transfers.

## What is proved

For a finite vertex set of size $n$, write $W[d]=\sum_{x,y}W_{xy}d(x,y)$. These are ordered pairs. An undirected instance can put its weights in just one orientation, or give both orientations the same weights. A cut has distance one on separated pairs and zero elsewhere. Only cuts of positive demand enter the minimum.

Capacities and demands are nonnegative. At least one off-diagonal demand must be positive. No symmetry, connectivity or uniform demand hypothesis is required. The SDP has $D[d]=1$, $d(x,y)=\|v_x-v_y\|_2^2$ and the triangle inequalities **on the squared distances**. Distinct vertices can coincide. The objective is $C[d]$.

| Theorem | Conclusion |
| --- | --- |
| `SC.integrality_gap` | An optimal cut exists and $\mathrm{SDP}\le\mathrm{OPT}\le K\sqrt{\ln n}\,\mathrm{SDP}$, with $K=2{,}415{,}919{,}104$. |
| `SC.sdp_as_matrices` | The vector infimum equals the infimum over symmetric PSD matrices with demand normalization and the triangle constraints. |
| `SC.euclidean_embedding` | At most $n$ coordinates suffice for $2^{-25}d(x,y)\le\|f(x)-f(y)\|_2\le36\sqrt{\ln n}\,d(x,y)$. |
| `SC.rational_infimum` | With rational data, restricting the normalized SDP to exactly feasible rational matrices leaves its infimum unchanged. |
| `SC.gram_rounding` | For any feasible rational Gram matrix of positive demand, even without normalization, the best of $m$ trials has sparsity at most $K\sqrt{\ln n}\,C[d]/D[d]$ with probability at least $1-(1-2^{-26})^m$. |
| `SC.polynomial_randomness` | The input matrix bit bound and vertex count give a polynomial upper bound on the Boolean array length per trial. `SC.tapeLength_le` extends the bound to every symmetric rational matrix. |
| `SC.rounding_reduction` | A zero-cost cut or one certified additive SDP solution gives a cut within $2K\sqrt{\ln n}$ of the real SDP value with probability at least $1-2^{-t}$ using $2^{26}t$ trials. |
| `SC.rational_guarantee` | A single rational solver point satisfying this guarantee exists for all confidence levels. This is an existence statement. |

Here the constants are deliberately loose. The guarantee uses the probability of a good **returned cut**. It places no bound on the expected ratio over all random outcomes. The real SDP value is an infimum, and the proof does not need it to be attained.

## Read the proof in four steps

### 1. A local smoother has two jobs

Project the vectors onto a single random sign vector to get $G$. At scale $r$, average $G$ in each ball $B(z,4r)$ to obtain $X_z$. At $x$, take the midpoint of the largest and smallest $X_z$ in a ball about $x$. Average these midpoints over a grid of radii in $[r,2r)$. Call the answer $H_r(x)$.

The estimates in [Embedding.Smoother](Embedding/Theory/Smoother.lean) explain the choice of midpoint. First, $\mathbb E(H_r(x)-G_x)^2\le12r$. To prove this, [Embedding.Cube](Embedding/Theory/Cube.lean) expresses the midpoint using a maximum at antipodal signs. The squared change across the cube is bounded by edge changes. The maximizing vector at a vertex controls the changes along all edges descending from that vertex.

Second, when $h=d(x,y)\le r$,

$$
r\,\mathbb E\big(H_r(x)-H_r(y)\big)^2
\le 896 h^2\log\frac{|B(x,7r)|}{|B(x,r)|}.
$$

[Embedding.Radii](Embedding/Theory/Radii.lean) shifts the averaging grid. Only the ends of the two sums need an error bound. [Embedding.Entropy](Embedding/Theory/Entropy.lean) compares all relevant averages to a common inner ball, using the exponential moment in [Embedding.Moments](Embedding/Theory/Moments.lean). The logarithm vanishes when the ball does not grow. An extra additive constant per scale would spoil the summation.

### 2. The signs at the second stage do the orthogonalization

[Embedding.Scales](Embedding/Theory/Scales.lean) uses the same greedy scan for real and rational radii, separating successive choices by a factor of at least eight. Use rational weights $\sqrt r/2\le w_r\le\sqrt r$. One can **reuse the same first projection at every scale**. Conditional on that projection, independent signs $\sigma_r$ cancel cross terms in $F=\sum_r\sigma_r w_r H_r$. The small radii sum geometrically. The large radii have disjoint growth intervals, so their logarithms sum to at most $\log n$. See [Embedding.Bounds](Embedding/Theory/Bounds.lean) and [Rounding.Sampler](Rounding/Theory/Sampler.lean).

The lower bound only needs one radius. For each positive $h$ there is an $r$ between $h/32768$ and $h/4096$ at which the smoothing error is small compared to the original projected separation. Pairing the two signs at this radius preserves a constant fraction of the separation, even after clipping. [Embedding.Separation](Embedding/Theory/Separation.lean) and [Embedding.Clip](Embedding/Theory/Clip.lean) prove

$$
\mathbb E\min\{|F(x)-F(y)|,h\}\ge2^{-25}h,
\qquad \mathbb E|F(x)-F(y)|^2\le36^2(\ln n)h^2.
$$

Keeping every sign outcome as a coordinate gives the embedding. [Relaxation.Gram](Relaxation/Theory/Gram.lean) factors the real matrix using Mathlib’s `Matrix.PosSemidef` and represents the embedding in $n$ coordinates. This embedding argument is existential.

### 3. Demand clipping gives a probability bound

Sum the clipped lower estimate with demand weights. On every outcome the clipped demand is at most $D[d]$. On a failed outcome it is also controlled by the sampled capacity times a fixed factor. Subtract that contribution from the lower estimate to get the success probability $2^{-26}$. This argument works even when all the demand sits on one pair. See [Rounding.Success](Rounding/Theory/Success.lean). Clipping is used only in the analysis.

[Rounding.Sweep](Rounding/Theory/Sweep.lean) applies the [uniform sweep’s coarea identity](../../../Algorithms/Cut/Common/Theory/Sweep.lean) to shifted scores, then selects a positive-demand threshold. [Rounding.Basic](Rounding/Theory/Basic.lean) proves that an observed score can realize any winning cut. [Reduction.RationalSweep](Reduction/Theory/RationalSweep.lean) scans those scores and breaks ties by the lower threshold. [Relaxation.Minima](Relaxation/Theory/Minima.lean) first takes a minimum over cuts. That minimum, divided by the rounding factor, is a lower bound on every feasible objective, hence also on their infimum.

### 4. Replace the real data by exact rational data

[Relaxation.Perturb](Relaxation/Theory/Perturb.lean) rounds symmetric entries upward within $\delta$ and adds $(n+3)\delta I$. The quadratic form error is bounded by $n\delta\|u\|_2^2$. The increases in off-diagonal squared distances lie in $[(2n+4)\delta,(2n+8)\delta]$, so even a tight triangle survives. All distances weakly increase. Renormalization by the new demand therefore divides the objective by at least one. [Relaxation.Density](Relaxation/Theory/Density.lean) obtains the equality of infima.

For a **supplied** rational matrix, [Elimination.Eliminate](Elimination/Theory/Eliminate.lean) skips zero pivots and expands positive reciprocal pivots into rational squares by base-four digits. [Elimination.Growth](Elimination/Theory/Growth.lean) controls the bit lengths. Multiplication by the product of the nonzero pivots already used turns each residual minor into an original bordered minor. This controls both the multiplier and individual entries. If the absolute numerators and denominators of the input matrix are at most $2^b$, define

$$
L=(n+1+bn^2+b)(n+1).
$$

The factor has at most $3n(2L+1)$ coordinates. There are at most $n^2$ scale signs. A trial uses at most $3n(2L+1)+n^2$ independent fair bits. [Rounding.Tape](Rounding/Theory/Tape.lean) gives a computable bijection from Boolean arrays to the sign choices.

[GramRAM.work](Gram/Work.lean) implements this factorization on the rational RAM. Use `GramRAM.symmetric` with symmetry and the entry bound above. The input consists of $n$, $b$ and a length-prefixed row-major matrix. The program computes $k=2L+1$, saves each pivot column, extracts the reciprocal's [square vector](Digits/Work.lean) and updates the residual in place. It returns the transpose of `SC.factor` as a rectangular table. Stacking blocks from the end keeps the original coordinate order for the random signs. The through-halt cost is at most $31+n(16n^2+36kn+9n+90(2k+1)^2+24)$. The [singular example](../../../Tests/Cut/Nonuniform/Gram.lean) checks a vanished pivot and a repeated coordinate.

[Project.work](Projection/Work.lean) reads the transposed coordinate table and a vector of Boolean words. Its output vector starts with the signed projection and continues with the row-major squared-distance matrix. For $m$ coordinates and $n$ vertices it takes at most $21+n(14m+9)+n^2(15m+9)$ instructions through halt. The two loops are separately callable to reuse the distances across trials.

[Radii.work](Radius/Work.lean) lists the chosen radii from a raw distance matrix in the order of `SC.unpack`. Each search takes the least positive candidate at or above the current threshold. With $m$ output scales, $19+12n^2+m(12n^2+10)$ instructions cover all searches, writes and halt. The bound includes a final unsuccessful search, even for an empty matrix.

[WeightRAM.work](Weight/Work.lean) computes the exact scale weight from one rational cell. For $r=a/b$ in lowest terms, the program recovers $b$, computes $|a|b$, takes its integer square root and divides by $b$. It uses at most $44(1+\lceil\log_2(|a|b+1)\rceil)^2$ rational RAM instructions through halt.

The grid can have exponentially many positions. [Reduction.Fast](Reduction/Theory/Fast.lean) and [Reduction.Frequencies](Reduction/Theory/Frequencies.lean) count the whole interval of indices giving each distinct ball by computing its two endpoints. At most $n$ terms remain per vertex and scale. The executable route uses `fastScore`. [Reduction.Exact](Reduction/Theory/Exact.lean) provides a separate reference implementation based on precomputed tables.

[Compressed.work](Grid/Work.lean) computes the contributions for one vertex and scale on the rational RAM given the mesh length, entry indices and inner means. A scan at each entry finds the next event, extrema and number of ties. [Grid.Price](Grid/Theory/Price.lean) proves that sharing an interval's contribution across its ties gives the original weighted sum over distinct balls. Grid indices are field elements. The bound of $16n^2+21n+14$ includes returning the scalar through halt. [Tests.Cut.Nonuniform.Grid](../../../Tests/Cut/Nonuniform/Grid.lean) includes a $10^{80}$-position grid with three vertices and 16-bit addresses.

[MeshRAM.work](Mesh/Work.lean) starts from a distance matrix, one projected vector, a vertex and a radius. It builds the mesh, computes both rows and runs the compressed scan. With $b=\lceil\log_2 m\rceil$ for mesh length $m$ and $L$ the largest ceiling logarithm of an entry index (zero for index zero), the through-halt bound is $39n^2+57n+43+11b+11nL$. Only the address space for the input and two rows has to fit in words. [Tests.Cut.Nonuniform.Mesh](../../../Tests/Cut/Nonuniform/Mesh.lean) exercises a mesh of length $10^{80}+1$ as well as zero and negative radii.

[TrialRAM.tape_row](Trial/Row.lean) computes a whole score row from the first projection, the distances, the selected radii and the second block of bit words. It computes each weight and grid contribution, and charges the sign conversion, products, additions, output writes and loop control. For $m$ scales its block cost is at most $3+n(9+m(P+4))$, where $P$ is the maximum [term budget](Trial/Call.lean) over vertex and scale pairs. This bound depends only on the distances. [Trial.Math](Trial/Theory/Reindex.lean) identifies the two blocks with the exact tape bijection, including the case of no scales.

## Why sharpness of the embedding does not settle the cut lower bound

The Hamming cube on $k$ bits has squared Euclidean distances given by the ordinary zero-one coordinates. [Embedding.Cube](Embedding/Theory/Cube.lean) uses the same four-point inequality as the midpoint estimate. For every Euclidean-valued $f$, the sum of squared lengths of antipodal diagonals is at most the sum, over all coordinates, of the squared lengths of the corresponding one-bit flips. If $f$ never contracts distances and has Lipschitz constant $L$, this gives $2^k k^2\le 2^k k L^2$. The rescaled coordinate map attains equality in the distortion bound.

Yet Hamming distance is a sum of coordinate cuts. [Embedding.CubeCuts](Embedding/Theory/CubeCuts.lean) proves directly that one of those cuts of positive demand has sparsity at most $C[d]/D[d]$. The statements are `SC.cube_sharpness`, `SC.cube_attains` and `SC.hamming_rounding`.

## How to use the code

To run one deterministic trial on the three-vertex path, import the [path fixture](../../../Tests/Cut/Nonuniform/Rounding.lean) explicitly.

```lean
import Tests.Cut.Nonuniform.Rounding
open SC.Examples

#eval SC.fromBits Q cap dem (m := 1) (fun _ _ => true)  -- {1, 2}
```

For a new instance, use rational capacities and demands on a finite, linearly ordered vertex type.

1. Call `SC.freeCut C D`. A returned component is an optimal cut of zero cost.
2. If there is no such cut, the required solver tolerance is `SC.tolerance C D`. It is the minimum of 1 and the positive capacities, divided by total demand. [Relaxation.Zero](Relaxation/Theory/Zero.lean) proves this is a lower bound on the SDP value by applying coarea to distance from each demand endpoint.
3. Use `Q := SC.Solver.point C D` for vertices indexed by `Fin n`. The [point theorem](Solver/Theory/Point.lean) gives a symmetric rational PSD matrix $Q$ with exact triangles, $D[d_Q]=1$ and objective at most the real SDP value plus this tolerance. This is the specification `SC.SolverPoint C D Q`.
4. Supply independent fair bits as `w : Fin m → Fin (SC.tapeLength Q) → Bool`. Call `SC.run C D Q w` for the combined procedure or `SC.fromBits Q C D w` for rounding alone. A trial without an admissible threshold returns the empty set. The best-trial routine discards such a failure whenever it has a positive-demand alternative.

In the three-vertex path example the capacities on the two edges are 1 and 4. The demand is one unit between the endpoints. The optimum cuts off vertex 0. On the unnormalized path Gram matrix the three all-positive bits give scores $0,1/64,1/32$. The sweep returns $\{1,2\}$. Switching one coordinate sign makes the endpoints tie, so no threshold has positive demand. The example checks both outcomes.

The examples use small deterministic arrays to test the functions. They do not try to run the conservative worst-case repetition count.

## Verification and limits

Run these commands from the repository root with the [pinned toolchain](../../../lean-toolchain). The default build includes the examples, and the [project audit](../../../Audit.lean) checks the dependencies of every declaration in this library.

```sh
lake build
lake env lean -DwarningAsError=true Tests/Cut/Nonuniform/Examples.lean
lake env lean -DwarningAsError=true Audit.lean
```

For a focused build including the examples, use `lake build Applications.Cut.Nonuniform Tests.Cut.Nonuniform`.

**Scope.** This is a discrete variant of the smoothing proof, with finite sign averages and discrete radius grids. It does not formalize the Gaussian coupling, the stronger random-zero-set statements, or the matching lower bound. The [binary solver](Solver/Binary/Accuracy.lean) computes the required point, an entry bit bound and a sufficient coin allocation from the weights and confidence parameter. The analytic compression of a competitor in [Cap](Solver/Theory/Cap.lean) bounds the search without computing real exponentials. The older rational RAM estimates above cover separately initialized calls.

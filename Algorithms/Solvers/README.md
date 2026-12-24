# Linear solvers and optimization

Open `MatrixAlgorithms`. Use [Richardson on plans](Richardson/Program.lean)
for an iteration count supplied with the input, [the error estimate](Richardson/Theory.lean)
for just the mathematics, and [the iteration client](../../Tests/Solvers/Iteration.lean) for an example.

## Source map

| Task | Where to look |
|---|---|
| Repeated queries | [Plans](Richardson/) uses [stored plans](../Matrix/Operator/Plans.lean) with a runtime count. [Dense](Richardson/Dense/) specializes the loop to one dense representation. |
| Control buffer reuse | [Preconditioned](Preconditioning/) uses the stronger write guarantee of operator families. |
| Accelerate a solve | [Chebyshev](Chebyshev/) uses two stored operators, a spectral interval and a relative tolerance. |
| Minimize error over a Krylov subspace | [Conjugate gradient](ConjugateGradient/) solves consistent systems in at most rank(BA) iterations. |
| Use a supplied factor | [Factor](Factorization/) applies a sequence of sparse edits. |
| Optimize using separation | [Ellipsoid](Ellipsoid/) uses rational central cuts and proves geometric and binary complexity guarantees separately. |
| Optimize over affine matrix constraints | [SDP](SDP/) handles exact equations, PSD blocks, relative interior and controlled residuals. |
| Solve a box-simplex game | [BoxSimplex](BoxSimplex/) bounds the primal-dual gap under controlled exponential errors. |
| Optimize on a box | [Projected](ProjectedGradient/) computes a step count from an accuracy request. |

[Mathematics](Theory.lean) · [Tests](../../Tests/Solvers/) · [Project index](../../docs/TOPICS.md)

## Preconditioned Chebyshev iteration

[Problem.solve_approx](Chebyshev/Accuracy.lean) solves Ax = b to relative
energy tolerance ε > 0. Supply the initial x, the two stored operators A
and B, and spectral bounds 0 < m ≤ M. A fixed zero word fills the count slot.
B applies the inverse preconditioner.
The [hypotheses](Chebyshev/Theory/Spectrum.lean) require A positive
semidefinite, A and ABA symmetric, and mA ≤ ABA ≤ MA in quadratic form.
For every solution z, the returned error in the A-seminorm is at most
ε times the initial error. Singular consistent systems are included.

The [convergence proof](Chebyshev/Theory.lean) gives at most
k = ⌈√(M/m) log(2/ε) / 2⌉₊ calls to each operator. The [stopping test](Chebyshev/Theory/Stopping.lean)
compares (M−m)ⁱ with εaᵢ, where a₀ = 1, a₁ = M+m and
aᵢ₊₂ = 2(M+m)aᵢ₊₁ − (M−m)²aᵢ. The weights stay positive even when M = m.
The loop needs no logarithms, square roots or iteration counter.

One 33-register exact-real program per pair of operator families handles
all dimensions and tolerances. If T bounds the combined cost of the two
operator calls on each executed iteration, the budget through halt is
4n+43+k(T+32n+45) instructions. At every prefix at most 40n+85+T memory
cells have changed relative to the encoded input. The address width is
logarithmic in the encoded extent and program size, independent of ε.
[Work](Chebyshev/Work.lean) also supports a supplied iteration count.
[Tests](../../Tests/Solvers/ChebyshevRAM.lean) exercise the tolerance test.

For z stored coordinates and a supplied factor of q ordered edits, the
[sparse solver](Chebyshev/Sparse.lean) takes at most 56n+16z+34q+90
instructions per pass. Given compatibility and symmetry, use the interval
[1/3,1]. If 2⁻ᵖ ≤ ε, at most ⌈9(p+1)/17⌉ passes suffice. Factor
construction is separate. The [input checks](Chebyshev/Fit.lean) prove
that operator indices and headers fit the stated logarithmic width.
The [singular test](../../Tests/Solvers/ChebyshevSparse.lean) uses
repeated coordinates and a zero pivot. It checks an exact threshold
tie and returns [3,7] in at most 285 instructions at eight bits.

A [zero-start solve](Chebyshev/Theory/Recursive.lean) also defines a
linear preconditioner. Choose 0 < ε < 1 for the inner problem with matrix A.
For an outer matrix C satisfying ℓA ⪯ C ⪯ uA with ℓ > 0,
`Spectrum.refined` followed by `Spectrum.transfer` gives the interval
[ℓ(1−ε),u(1+ε)] even in the singular case. The stopping index is independent
of the right-hand side. For j inner and k outer passes, `nested_queries`
charges k calls to C and kj calls to each inner operator. This is an
operator-query estimate for generic nested calls. For dense network
matrices, the [halving solver](../Laplacian/Schur/Machine/Solve.lean)
constructs a chain and materializes its action in cubic time. The
[through-halt theorem](../Laplacian/README.md#sparsification-and-elimination)
includes quadratic peak space and at most ⌈log(2/ε)⌉₊ outer iterations.

### A zero denominator in the printed recurrence

The P-Chebyshev pseudocode in [Koutis, Miller and Peng, §9, p. 15](https://arxiv.org/pdf/1003.2958v3#page=15)
uses α₁ = 2/d with d = (M+m)/2 and c = (M−m)/2. Take A = diag(1/8,3/8),
B = I and the tight interval [1/8,3/8]. Then α₁ = 8 and
β₂ = (cα₁/2)² = 1/4, so d−β₂ vanishes. This concerns the printed
recurrence. The [checked example](../../Tests/Solvers/ChebyshevKMP.lean)
also runs the normalized recurrence above, whose first correction uses
1/d. From zero with b = (1,0), the successive first coordinates are 4
and 48/7.

## Preconditioned conjugate gradient

The [iteration](ConjugateGradient/Theory/Iteration.lean) uses
[Hestenes–Stiefel §3](https://nvlpubs.nist.gov/nistpubs/jres/049/jresv49n6p409_a1b.pdf#page=3)
with [preconditioned residuals](https://netlib.org/templates/templates.html).
It stores x, the residual r, the previous direction and the previous rᵀBr.
Total field division gives zero for a missing first multiplier or an update
after convergence. With a nonzero residual, the
[orthogonality invariant](ConjugateGradient/Theory/Orthogonality.lean)
proves the denominator pᵀAp cannot vanish.

For any solution y and the same spectral interval as Chebyshev, the iterate
[minimizes](ConjugateGradient/Theory/Krylov.lean) the energy of x−y over the
initial point plus the Krylov subspace generated by BA and the initial Br.
It solves the system exactly within rank(BA) iterations, including singular
systems. Comparing to the Chebyshev iterate gives the same
[square-root condition number bound](ConjugateGradient/Theory.lean) without
passing either endpoint to the iteration.

The [rational array implementation](ConjugateGradient/Theory/Rational.lean)
uses [shared vector operations](../Matrix/Core/Theory/RationalVector.lean).
The [tests](../../Tests/Solvers/ConjugateGradient.lean) include a
preconditioner that is self-adjoint only on the matrix image. For k passes,
`runWith_queries` counts k+1 matrix queries and k preconditioner queries.
The initial matrix query forms the residual even at k = 0.

The [RAM program](ConjugateGradient/Work.lean) takes the same input as
preconditioned Richardson with a fixed zero in the rate slot. It uses 24
registers and three temporary vectors. Two checked divisions implement the
total quotients. If the initial matrix query costs U and the two queries
together cost at most T per pass, `RAM.solve_correct` proves the same
guarantees through halt in U+17n+40+k(T+51n+55) instructions. Peak changed
cells are at most U+T+72n+92. The word width is logarithmic in the encoded
length for a count fitting in one word. In particular k = n fits.
The [assembled regression](../../Tests/Solvers/ConjugateGradientRAM.lean)
continues after the residual vanishes, returns 3 and bounds every prefix
by 202 changed cells at eight bits.

For [sparse exact solving](ConjugateGradient/Sparse.lean), start with a
coordinate list of m entries and choose the identity preconditioner.
`RAM.sparse_exact` covers any consistent symmetric positive semidefinite
system without spectral bounds. In n iterations it charges at most
21n+16m+55+n(62n+16m+73) instructions, including each identity copy.
Peak changed cells are at most 87n+32m+125 and the width is logarithmic in
n+m+1. The run and resource bounds hold even on inconsistent systems.
In general the exact termination theorem requires only that the pairing
induced by B on the image of A is symmetric and rᵀBr is nonzero there
for every nonzero r.

## Richardson iteration

For the mathematical estimate alone use [`Algorithms.Solvers.Richardson.Theory`](Richardson/Theory.lean). The [diagonal example](../../Tests/Solvers/Convergence.lean) derives a geometric rate with no machine hypotheses.

For a square matrix A, the [verified step](Richardson/Dense/Step.lean) computes

\[
x_{i+1}=x_i+\eta(b-Ax_i).
\]

The [input](Richardson/Dense/Input.lean) extends a dense instance with b, the rate η and an iteration count k. Each step computes the image, overwrites that scratch vector with the scaled residual, then adds it to the current iterate. Only these two vectors may change. The matrix and right-hand side remain available on every pass.

[`Richardson.solve_run`](Richardson/Dense/Work.lean) gives an instruction bound of **22 + k(9n² + 39n + 21)**, including setup and halt. `solve_uniform` uses a single program for all input dimensions and iteration counts. For a prescribed schedule k(n), `solve_work` gives O(1 + k(n)(n + 1)²). The iteration count remains an encoded input and must fit the word width. These theorems compute the requested iterate. [The shared convergence proof](Richardson/Theory.lean) supplies an error estimate under a contraction hypothesis. `Richardson.solve_approx` proves that the output of the assembled program satisfies that estimate within the same instruction budget.

[Tests.Solvers.Dense](../../Tests/Solvers/Dense.lean) verifies the unchanged result for zero iterations and two half steps on the scalar identity system. The latter returns 3 in at most 160 instructions.

## Preconditioned Richardson iteration

The [general program](Preconditioning/Work.lean) applies two square operators at each step,

\[
x_{i+1}=x_i+\eta B(b-Ax_i).
\]

[The layout](Preconditioning/Input.lean) contains the initial x, b and a length-prefixed A, followed by η, k and a length-prefixed B. Matrix lengths may differ. Each operator has its own memory slice, so even two unrelated coordinate lists can be used together. The iterate overwrites the entries of x. The other inputs survive. Reserve one cell after B for pointer arithmetic, then two vectors with reuse enabled or three with separate storage.

[The step](Preconditioning/Step.lean) invokes A once, subtracts the result from b, invokes B once, then performs an [in-place scaled addition](../Matrix/Vector/Axpy.lean). With reuse enabled the residual replaces the image of A. [The loop proof](Preconditioning/Loop.lean) records actual execution boundaries and establishes the same price for either placement. For iteration i let Mᵢ be the sum of the prices of A on xᵢ and B on b − Axᵢ. The bound including halt is

\[
23 + \sum_{i<k} (M_i + 21n + 23).
\]

The fixed 23 covers 20 setup instructions, two exit instructions and halt. The per-step 23 includes pointer moves, counter initialization inside the two local vector loops, their exits and the outer counter and control instructions. `envelope` accepts separate uniform price bounds along the actual trajectory. `solve_uniform` handles a runtime count and `solve_work` exports Frontier asymptotic complexity. `solve_approx` gives the Euclidean error bound for every solution and contraction factor satisfying the mathematical hypotheses. Neither is used by the machine.

For [diagonal preconditioning](Preconditioning/Diagonal.lean), the entries of B are supplied. With z stored coordinates, the bounds for the two placements are as follows.

| Operator | Instructions including halt | Upper bound on first address after scratch |
|---|---|---|
| Dense | 23 + k(9n² + 42n + 34) | n² + 7n + 9 |
| Coordinate list | 23 + k(35n + 16z + 42) | 6n + 3z + 11 |

`dense_bound` and `sparse_bound` give uniform Frontier complexity with constant 42 and sizes (k+1)(n²+n+1) and (k+1)(n+z+1). The iteration count must fit. [The regression](../../Tests/Solvers/Preconditioned.lean) uses two coincident unit entries, a diagonal of 1/2, right side 6, initial value 0 and rate 1. Both placements return [3] in at most 241 instructions for two steps.

## Box-simplex games

For a matrix with column ℓ₁ norms at most one, [solve_spec](BoxSimplex/Theory/Convergence.lean)
bounds the saddle gap after N positive steps by (1 + 64 log d)/N + 160δ.
Here d is the simplex dimension and the log of each evaluated exponential
must be within δ of its argument. The [prox proof](BoxSimplex/Theory/Oracle.lean)
uses the auxiliary distribution as in [Jambulapati and Tian, Algorithm 3](https://arxiv.org/pdf/2303.15627v2#page=15).
The expanded Algorithm 4 line 17 prints the current distribution as the
base. `different_base` proves the outputs differ whenever the two bases do.
The gap theorem concerns the mathematical iteration.

## Box-constrained quadratic optimization

The [mathematics](ProjectedGradient/Theory.lean) and [machine interface](ProjectedGradient/Work.lean) have separate imports. For any stored square operator A, minimize $x^T A x/2-b^T x$ between coordinate bounds $l$ and $u$. Each pass computes

$$
x_{i+1}=\min(u,\max(l,x_i+(b-Ax_i)/L)).
$$

Supply a feasible initial vector, the box, A, b, a positive curvature bound L and a positive absolute objective tolerance ε. The [accuracy program](ProjectedGradient/Accuracy.lean) computes $D^2=\sum_j(u_j-l_j)^2$, $1/L$ and $k=1+\lceil LD^2/(2\varepsilon)\rceil$ on the exact-real RAM. Its [conversion loop](ProjectedGradient/StepCount.lean) advances field and word counters together. The input contains a zero word for that counter. No iteration schedule or minimizer is supplied.

For any competitor y in the box, `Box.convergence` bounds the last iterate's objective gap by $LD^2/(2k)$ when k is positive. It requires symmetry and $0\le v^T A v\le L v^T v$ for every v. The [assembled theorem](ProjectedGradient/Accuracy.lean) `Problem.accurate` produces one feasible answer with objective at most that of **every** feasible competitor plus ε. The program does not test these hypotheses. Without them it still computes the prescribed iterate.

The input stores x, b and the operator, then L, the counter, the two bounds and ε. Vectors and operator data are length-prefixed. The result replaces x. Two scratch vectors follow ε. `Problem.Fits` accounts for the encoding, scratch, k and label addresses. `fits_some_width` proves this domain is nonempty. A single program per operator family works for every dimension, tolerance and admitted width.

| Operator | Bound through halt |
| --- | --- |
| Query cost at most T on the trajectory | 10n + 39 + k(T + 50n + 42) |
| Dense | 10n + 39 + k(9n² + 61n + 49) |
| Coordinate list with z entries | 10n + 39 + k(54n + 16z + 57) |
| Diagonal | 10n + 39 + k(60n + 46) |

[Update.repeat](Preconditioning/Iteration.lean) charges each actual query. The [gradient step](ProjectedGradient/Iteration.lean) includes a 7n+3 identity copy of the residual. [Projected.Projection](ProjectedGradient/Projection.lean) uses two in-place passes. [Problem.call](ProjectedGradient/Accuracy.lean) works on an encoded prefix with arbitrary initial scratch contents. The [regressions](../../Tests/Solvers/Projected.lean) check opposite active faces and dimension zero at eight bits.

## Sparse factors

[An edit](Factorization/Theory.lean) adds a multiple of one coordinate to a different coordinate. The ordered list of edits acts by B. Its adjoint applies the list in reverse order with source and destination exchanged. [The two passes](Factorization/Pass.lean) share a single coordinate list and update the vector in place. Unlike a sparse product, a source can already contain the result of a previous edit. `Kernel.scatterFold_spec` tracks the whole current vector through the traversal. For q edits, `forward` costs at most 16q + 3 and `backward` costs at most 18q + 3 before caller setup and halt.

[The correction](Factorization/Correction.lean) computes Bᵀ D⁻¹ B in place for an ordered list of q edits and n pivots. [The stored operator](Factorization/Operator.lean) reads three length-prefixed arrays followed by a length-prefixed pivot vector. With pointers and dimensions supplied, `stored_spec` costs 34q + 13n + 26. The `SparseFactor.family` operator copies its input to the output first and costs 34q + 20n + 30. Both preserve factor storage and use total division when a pivot vanishes.

[The factored solver](Factorization/Work.lean) takes a coordinate matrix with z entries and a supplied factor. For runtime k the complete program costs at most 23 + k(45n + 16z + 34q + 68). `factored_bound` proves uniform logarithmic-word complexity with size (k+1)(n+z+q+1). The separate `energy_run` theorem assumes a symmetric matrix, a positive factor satisfying `Good`, initial iterate zero, rate one and k = 4p. For any solution the relative energy norm error is at most 2⁻ᵖ. [The assembled check](../../Tests/Solvers/Factor.lean) runs two dependent edits and returns [4, 9] under both placements. With zero pivots the result is [0, 0] and only the execution guarantee applies.

## Verification

```sh
lake build Solvers
lake env lean --run Replay.lean Solvers
```

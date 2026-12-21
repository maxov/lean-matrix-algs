# Linear solvers

Open `MatrixAlgorithms`. Use [Richardson on plans](Plans/Richardson.lean)
for an iteration count supplied with the input, [the error estimate](../AlgorithmMath/Matrix/Solver/Convergence.lean)
for just the mathematics, and [the iteration client](../AlgorithmTests/Matrix/Solver/Iteration.lean) for an example.

## Source map

| Task | Where to look |
|---|---|
| Repeated queries | [Plans](Plans/) uses [stored plans](../MatrixKernels/Operator/Plans.lean) with a runtime count. [Dense](Dense/) specializes the loop to one dense representation. |
| Control buffer reuse | [Preconditioned](Preconditioned/) uses the stronger write guarantee of operator families. |
| Use a supplied factor | [Factor](Factor/) applies a sequence of sparse edits. |
| Optimize on a box | [Projected](Projected/) computes a step count from an accuracy request. |

[Mathematics](../AlgorithmMath/Matrix.lean) · [Tests](../AlgorithmTests/Matrix/Solver/) · [Project index](../docs/TOPICS.md)

## Richardson iteration

For the mathematical estimate alone use [`AlgorithmMath.Matrix.Solver.Convergence`](../AlgorithmMath/Matrix/Solver/Convergence.lean). The [diagonal example](../AlgorithmTests/Matrix/Solver/Convergence.lean) derives a geometric rate with no machine hypotheses.

For a square matrix A, the [verified step](Dense/Step.lean) computes

\[
x_{i+1}=x_i+\eta(b-Ax_i).
\]

The [input](Dense/Input.lean) extends a dense instance with b, the rate η and an iteration count k. Each step computes the image, overwrites that scratch vector with the scaled residual, then adds it to the current iterate. Only these two vectors may change. The matrix and right-hand side remain available on every pass.

[`Richardson.solve_run`](Dense/Work.lean) gives an instruction bound of **22 + k(9n² + 39n + 21)**, including setup and halt. `solve_uniform` uses a single program for all input dimensions and iteration counts. For a prescribed schedule k(n), `solve_work` gives O(1 + k(n)(n + 1)²). The iteration count remains an encoded input and must fit the word width. These theorems compute the requested iterate. [The shared convergence proof](../AlgorithmMath/Matrix/Solver/Convergence.lean) supplies an error estimate under a contraction hypothesis. `Richardson.solve_approx` proves that the output of the assembled program satisfies that estimate within the same instruction budget.

[AlgorithmTests.Matrix.Solver.Dense](../AlgorithmTests/Matrix/Solver/Dense.lean) verifies the unchanged result for zero iterations and two half steps on the scalar identity system. The latter returns 3 in at most 160 instructions.

## Preconditioned Richardson iteration

The [general program](Preconditioned/Work.lean) applies two square operators at each step,

\[
x_{i+1}=x_i+\eta B(b-Ax_i).
\]

[The layout](Preconditioned/Input.lean) contains the initial x, b and a length-prefixed A, followed by η, k and a length-prefixed B. Matrix lengths may differ. Each operator has its own memory slice, so even two unrelated coordinate lists can be used together. The iterate overwrites the entries of x. The other inputs survive. Reserve one cell after B for pointer arithmetic, then two vectors with reuse enabled or three with separate storage.

[The step](Preconditioned/Step.lean) invokes A once, subtracts the result from b, invokes B once, then performs an [in-place scaled addition](../MatrixKernels/Vector/Axpy.lean). With reuse enabled the residual replaces the image of A. [The loop proof](Preconditioned/Loop.lean) records actual execution boundaries and establishes the same price for either placement. For iteration i let Mᵢ be the sum of the prices of A on xᵢ and B on b − Axᵢ. The bound including halt is

\[
23 + \sum_{i<k} (M_i + 21n + 23).
\]

The fixed 23 covers 20 setup instructions, two exit instructions and halt. The per-step 23 includes pointer moves, counter initialization inside the two local vector loops, their exits and the outer counter and control instructions. `envelope` accepts separate uniform price bounds along the actual trajectory. `solve_uniform` handles a runtime count and `solve_work` exports Frontier asymptotic complexity. `solve_approx` gives the Euclidean error bound for every solution and contraction factor satisfying the mathematical hypotheses. Neither is used by the machine.

For [diagonal preconditioning](Preconditioned/Diagonal.lean), the entries of B are supplied. With z stored coordinates, the bounds for the two placements are as follows.

| Operator | Instructions including halt | Upper bound on first address after scratch |
|---|---|---|
| Dense | 23 + k(9n² + 42n + 34) | n² + 7n + 9 |
| Coordinate list | 23 + k(35n + 16z + 42) | 6n + 3z + 11 |

`dense_bound` and `sparse_bound` give uniform Frontier complexity with constant 42 and sizes (k+1)(n²+n+1) and (k+1)(n+z+1). The iteration count must fit. [The regression](../AlgorithmTests/Matrix/Solver/Preconditioned.lean) uses two coincident unit entries, a diagonal of 1/2, right side 6, initial value 0 and rate 1. Both placements return [3] in at most 241 instructions for two steps.

## Box-constrained quadratic optimization

The [mathematics](../AlgorithmMath/Matrix/Projected/Basic.lean) and [machine interface](Projected/Work.lean) have separate imports. For any stored square operator A, minimize $x^T A x/2-b^T x$ between coordinate bounds $l$ and $u$. Each pass computes

$$
x_{i+1}=\min(u,\max(l,x_i+(b-Ax_i)/L)).
$$

Supply a feasible initial vector, the box, A, b, a positive curvature bound L and a positive absolute objective tolerance ε. The [accuracy program](Projected/Accuracy.lean) computes $D^2=\sum_j(u_j-l_j)^2$, $1/L$ and $k=1+\lceil LD^2/(2\varepsilon)\rceil$ on the exact-real RAM. Its [conversion loop](Projected/StepCount.lean) advances field and word counters together. The input contains a zero word for that counter. No iteration schedule or minimizer is supplied.

For any competitor y in the box, `Box.convergence` bounds the last iterate's objective gap by $LD^2/(2k)$ when k is positive. It requires symmetry and $0\le v^T A v\le L v^T v$ for every v. The [assembled theorem](Projected/Accuracy.lean) `Problem.accurate` produces one feasible answer with objective at most that of **every** feasible competitor plus ε. The program does not test these hypotheses. Without them it still computes the prescribed iterate.

The input stores x, b and the operator, then L, the counter, the two bounds and ε. Vectors and operator data are length-prefixed. The result replaces x. Two scratch vectors follow ε. `Problem.Fits` accounts for the encoding, scratch, k and label addresses. `fits_some_width` proves this domain is nonempty. A single program per operator family works for every dimension, tolerance and admitted width.

| Operator | Bound through halt |
| --- | --- |
| Query cost at most T on the trajectory | 10n + 39 + k(T + 50n + 42) |
| Dense | 10n + 39 + k(9n² + 61n + 49) |
| Coordinate list with z entries | 10n + 39 + k(54n + 16z + 57) |
| Diagonal | 10n + 39 + k(60n + 46) |

[Update.repeat](Preconditioned/Iteration.lean) charges each actual query. The [gradient step](Projected/Iteration.lean) includes a 7n+3 identity copy of the residual. [Projected.Projection](Projected/Projection.lean) uses two in-place passes. [Problem.call](Projected/Accuracy.lean) works on an encoded prefix with arbitrary initial scratch contents. The [regressions](../AlgorithmTests/Matrix/Solver/Projected.lean) check opposite active faces and dimension zero at eight bits.

## Sparse factors

[An edit](../AlgorithmMath/Matrix/Factor/Basic.lean) adds a multiple of one coordinate to a different coordinate. The ordered list of edits acts by B. Its adjoint applies the list in reverse order with source and destination exchanged. [The two passes](Factor/Pass.lean) share a single coordinate list and update the vector in place. Unlike a sparse product, a source can already contain the result of a previous edit. `Kernel.scatterFold_spec` tracks the whole current vector through the traversal. For q edits, `forward` costs at most 16q + 3 and `backward` costs at most 18q + 3 before caller setup and halt.

[The correction](Factor/Correction.lean) computes Bᵀ D⁻¹ B in place for an ordered list of q edits and n pivots. [The stored operator](Factor/Operator.lean) reads three length-prefixed arrays followed by a length-prefixed pivot vector. With pointers and dimensions supplied, `stored_spec` costs 34q + 13n + 26. The `SparseFactor.family` operator copies its input to the output first and costs 34q + 20n + 30. Both preserve factor storage and use total division when a pivot vanishes.

[The factored solver](Factor/Work.lean) takes a coordinate matrix with z entries and a supplied factor. For runtime k the complete program costs at most 23 + k(45n + 16z + 34q + 68). `factored_bound` proves uniform logarithmic-word complexity with size (k+1)(n+z+q+1). The separate `energy_run` theorem assumes a symmetric matrix, a positive factor satisfying `Good`, initial iterate zero, rate one and k = 4p. For any solution the relative energy norm error is at most 2⁻ᵖ. [The assembled check](../AlgorithmTests/Matrix/Solver/Factor.lean) runs two dependent edits and returns [4, 9] under both placements. With zero pivots the result is [0, 0] and only the execution guarantee applies.

## Verification

```sh
lake build LinearSolvers
lake env lean --run Replay.lean LinearSolvers
```

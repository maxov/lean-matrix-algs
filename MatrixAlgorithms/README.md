# MatrixAlgorithms

`import MatrixAlgorithms` provides verified linear algebra on CSLib Frontier's exact-real RAM. The matrix kernels use fixed 24-register programs across all dimensions and all admitted word widths. The [common layout](Basic.lean) uses Frontier's product and length-prefixed list encodings.

For focused imports, see the [topic index](../docs/TOPICS.md#vectors-and-order-statistics). Start with [Vector.Basic](Vector/Basic.lean), [COO.Basic](COO/Basic.lean), [Dense.Basic](Dense/Basic.lean) or [Elimination.Basic](Elimination/Basic.lean) for the mathematical functions. Choose [Operator.Plans](Operator/Plans.lean) to compose operators or [Solver.Richardson](Solver/Richardson.lean) to iterate them.

## Vector operations

| Function | Input in memory | Result | Instructions including halt |
| --- | --- | --- | --- |
| `Vector.sum` | Two vectors of length n | First vector overwritten with their sum | 10n + 9 exactly |
| `Vector.twice` | Two vectors of length n | First vector overwritten with x + 2y | ≤ 20n + 12 |
| `Vector.squaredNorm` | List of n reals | Sum of squares | ≤ 7n + 9 |
| `Vector.squaredSum` | Two vectors of length n | Squared norm of the sum | ≤ 17n + 14 |
| `Vector.diagonal` | Diagonal entries and a vector of length n | First vector overwritten with the product | ≤ 10n + 9 |
| `Vector.scaled` | Vector of length n and one scalar | Vector overwritten with the scaled values | ≤ 8n + 9 |
| `Vector.pointwise (· - ·)` | Two vectors of length n | Coordinate differences | ≤ 10n + 9 |
| `Vector.pointwise min`, `Vector.pointwise max` | Two vectors of length n | Coordinate minima or maxima | ≤ 11n + 9 |
| `Vector.pointwise (· / ·)` | Two vectors of length n | Coordinate quotients | ≤ 13n + 9 |
| `Vector.reciprocals` | List of n reals | Reciprocal entries | ≤ 12n + 7 |
| `Vector.inner` | Two vectors of length n | Dot product at address zero | ≤ 9n + 11 |

[VectorWork](VectorWork.lean) proves `add_work`, `diagonal_work`, `scale_work` and `dot_work` as `RealComputableInO` theorems with size n and bound O(n + 1). The corresponding `_time` theorems count structured blocks. The final halt adds one instruction. [VectorChecks](VectorChecks.lean) instantiates all four assembled programs on empty inputs. [Lower bounds](Vector/LowerBound.lean) rule out zero-cost programs for dot product and addition with these encodings.

[Pointwise](Pointwise.lean) proves that any store-free scalar block satisfying `Kernel.Binary` at cost b gives a vector operation costing at most (b + 9)n + 9, including halt. The result replaces the first operand. Division and [reciprocals](Reciprocal.lean) agree with Mathlib even at a zero denominator. The reciprocal kernel can also write to separate storage.

[`Vector.reducePair_time`](VectorWork.lean) sums the results of a scalar operation across two vectors. A scalar block of cost b gives (b + 8)n + 11 including halt. Multiplication gives the dot product. The [flow energy proof](../GraphAlgorithms/FlowEnergy.lean) uses two multiplications.

[Fold](Fold.lean) uses the same scalar proof for `List.foldl f 0`. It loads the next entry into register 9 and keeps the accumulator in register 8. The measured kernel costs (b + 5)n + 4. Setup, output and halt add five steps. The [order check](VectorChecks.lean) runs `fun u v => v - u` on [7, 2] and returns −5.

[VectorCompose](VectorCompose.lean) proves the exact time on any memory starting with the encoded pair. `add_step` preserves the second operand, so the second addition needs no further pointer setup. `square_spec` reads each entry once.

[Update](Update.lean) proves the in-place loop by tracking the completed prefix. [Vector](Vector.lean) uses that rule for addition, reverse subtraction, diagonal multiplication and scaling. Either input to `zip_spec` can overlap the destination when each write leaves all future reads intact. [Dot](Dot.lean) preserves all memory. Each kernel documents the registers it preserves so that callers can keep other values live.

## Compile a scalar expression

[Vector.Reduction](Vector/Reduction.lean) connects a scalar proof to a live call and a uniform algorithm. Here is a complete client.

```lean
import MatrixAlgorithms.Vector.Reduction
open MatrixAlgorithms Cslib.GenericRAM.Algebraic

noncomputable def loss : Scalar (fun x y => (x-y)^2) := by compile_scalar

example : RealComputableInO Vector.squaredDistance (· + 1) Vector.PairInput.n :=
  loss.sum_work

example (n : ℕ) : loss.steps n = 10*n+11 := rfl
```

The [compiler](Scalar.lean) constructs a proof-carrying program by composing operations on an accumulator. Start from either argument, negate or square it, or combine the accumulator with the second argument using addition, subtraction, multiplication, total division, minimum or maximum. A product with the square of the second argument uses two multiplications by associativity. This grammar keeps the second argument live. General expression trees with two independently computed subexpressions need a separate implementation.

For a scalar cost b, [`sum_call`](Vector/Reduction.lean) reads two live vectors in at most (b+8)n+4 instructions, preserving memory. `sum_run` adds setup, output and halt to obtain (b+8)n+11. `sum_work` chooses a sufficient logarithmic width using the compiled code size. `zip_work` instead returns all pointwise results. Dot product costs 9n+11. Squared distance and weighted squares each cost 10n+11. [Tests](ReductionChecks.lean) include nested operations and a zero denominator.

### Compose passes or fuse them

The [client tutorial](Tutorial.lean) compiles (x − y)²y². [Pipeline](Pipeline.lean) also produces this sum by materializing the squared differences in place, then summing their products with y². `Pipeline.fusion` proves equality and a reduction of 9n + 3 in the bound for any compatible scalar pair. For this example the bounds are 12n + 11 and 21n + 14. [StoredPair](StoredPair.lean) also exports the intermediate pair in its original encoding and reloads it in five instructions. The [two-entry check](PipelineChecks.lean) verifies the value 13 within 35, 56 and 61 instructions respectively through halt. These are proved instruction bounds, independent of Lean elaboration speed.

## Indexed operations and reductions

| Function | Encoded input | Output | Instructions including halt |
| --- | --- | --- | --- |
| `Indexed.gathered` | m indices, vector | Gathered values replace the index list | ≤ 9m + 10 |
| [`Indexed.weighted_work`](WeightedScatter.lean) | m contributions, m indices, destination length n | Newly initialized vector | 4n + 11m + 18 |
| `Indexed.updated` | m contributions, m indices, vector | Vector updated in place | ≤ 11m + 12 |
| `List.sum` | List of n reals | One real at address zero | ≤ 6n + 9 |
| `Extrema.minimum`, `Extrema.maximum` | Nonempty vector of length n | An extremal value at address zero | ≤ 7n + 2 |

Each list has its own length word. [IndexedWork](IndexedWork.lean) proves both bounds in the number of requests, including repeated indices. Gather reads each index before overwriting it. The [kernel](Indexed.lean) can also write to a separate destination. [Scatter](Scatter.lean) reads the **current** destination for each addition, so duplicates accumulate. The [checks](IndexedChecks.lean) include the case of a full 256-cell address space with no updates.

[Total](Total.lean) and [Dot](Dot.lean) use the same read-only reduction loop. Its element block must preserve the accumulator in register 11. The program charges for evaluating an element, adding it, advancing the counter, the loop test and the back jump.

[Extrema](Extrema.lean) reads the first element, then makes n − 1 comparisons. The kernel proves `IsLeast` or `IsGreatest` of the input range. The public theorems compute its infimum or supremum. Both use the same header, final store and halt convention as the list sum.

## Sorting scores

[`Tournament.work`](Sort.lean) takes a length-prefixed list of n real keys. It returns two length-prefixed lists of indices, a permutation in nondecreasing key order and its inverse. [The tournament](Tournament.lean) stores indices with n as the exhausted marker. [Matches](TournamentMatch.lean) check for that marker before reading either key. The [build](TournamentBuild.lean) initializes all leaves and plays internal matches in descending order. Each [extraction](TournamentExtract.lean) records both ranks before [repairing](TournamentSort.lean) the path to the root.

`Tournament.run` provides one answer across all admissible widths. It costs at most 24 + 59n + 19n⌊log₂ n⌋ instructions through halt. It permits ties and empty input. For use inside another program, `Tournament.sort_spec` reads from an arbitrary base, allows dirty output and scratch, and preserves memory outside the two arrays and tree.

[Row medians](MedianWork.lean) apply the sort to each row of a dense table and return the entry at zero-based index ⌊n/2⌋, or zero on an empty row. For m rows the total is at most 16 + m(`sortTime n` + 12) through halt. [The callable version](MedianTail.lean) works with a table already in memory.

## Sparse matrices

[`COO.mulVec_work`](COO/MulVec.lean) proves O(m + z + 1) time for an m by n matrix with z stored entries. `COO.mulVec_exact` proves exactly **4m + 16z + 25** instructions including halt. [The encoding](SparseInput.lean) contains three length-prefixed arrays of row indices, column indices and weights, then the row count and the length-prefixed vector. The word width accounts for this entire layout and the output, even when n is much larger than z.

[The live call](Tests/LiveProduct.lean) takes exactly 4m + 16z + 24 instructions before halt. `COO.mulVec_time` specializes to initialized input. Use [`COO.mulVec_run`](Tests/Sparse.lean) for an assembled execution. [The kernel](SparseProduct.lean) initializes m zeros, then adds one product to the current output per stored entry. `Arrays.swap` gives a transpose view without moving cells. [The checks](SparseChecks.lean) verify two products with the same coordinate and a matrix with no columns.

[`COO.transpose_work`](Transpose.lean) materializes the transpose in **21z + 49** instructions or fewer, including halt. [Forward copy](Copy.lean) moves each array together with its length word. The program reads the two dimension words and writes them in reverse order. The result occupies 3z + 5 cells immediately after the original table. Both tables remain available.

## Rectangular matrices

[`Dense.mulVec_run`](Dense/MulVec.lean) computes Mathlib's `A.mulVec x` for an m by n matrix in at most **m(9n + 11) + 16** instructions including halt. [The input](DenseInput.lean) is the vector followed by a list of rows. Its length N is n + 2 + m(n + 1), including the length words. The input remains intact and the output occupies m + 1 cells immediately after it. The [kernel](Dense.lean) checks the final row pointer increment even on the last iteration.

[`Dense.mulVec_work`](Tests/Dense.lean) proves O(N + 1) time for all fitting inputs at Frontier's logarithmic width threshold. That threshold guarantees room for scratch. [DenseChecks](DenseChecks.lean) checks the assembled program on a 0 by 3 matrix and a 2 by 0 matrix.

## Row-major matrices

[The contiguous layout](RowMajor.lean) stores m and n followed by the length-prefixed [row-major enumeration](Flat.lean). Mathlib’s `finProdFinEquiv` gives the correspondence between each (i, j) and its position j + ni. Keeping both dimensions distinguishes matrices with empty data but different shapes.

| Function | Instructions including halt | Result |
| --- | --- | --- |
| [`Dense.sum`](DenseArithmetic.lean) | ≤ 10mn + 10 | Sum in the first matrix |
| [`Dense.scale`](DenseArithmetic.lean) | ≤ 8mn + 10 | Scaled matrix in place |
| [`Dense.transpose`](DenseTranspose.lean) | ≤ 11mn + 20 | New table after the input |
| [`Dense.mul`](MatrixProduct.lean) | ≤ 20mkn + 4mk + 33 | New m by k table after the two inputs |
| [`Matrix.trace`](Trace.lean) | ≤ 8n + 9 | Scalar at address zero |

The second operand of addition is a length-prefixed vector with the same shape as the first matrix. For scaling, the scalar follows the first matrix. The trace theorem uses the square restriction of the same encoding and reads just the n diagonal entries after setup.

For multiplication, two tables of shapes m by n and n by k are stored consecutively. [The product kernel](DenseProduct.lean) initializes mk zeros, then adds mkn contributions. `Dense.Product.mul_work` charges mk(n + 1) plus constant work. The logarithmic width accommodates both inputs, the output and the contribution count. [The checks](ProductChecks.lean) include a 2 by 0 times 0 by 2 product that must write four zeros.

## Ordered-field elimination

[Gauss–Jordan](GaussJordan.lean) starts at X = Aᵀ and computes one column of XA at each step. The [reduction invariant](Elimination.lean) shows that a zero pivot certifies singularity. `Elimination.gaussJordan_eq` includes singular and zero-dimensional matrices. The executable function works over ordered fields, including the rationals. `Elimination.solve_map` transports a nonsingular solve through a field embedding. These results have no machine dependencies.

### Inverse, solve and rank

[Checked inversion](CheckedInverse.lean) initializes $X=A^\top$ and maintains the left block $XA$ implicitly. At pivot k it forms just the current column v and writes each updated row to a second buffer before copying back.

$$
X_i \gets X_i+\frac{\delta_{ik}-v_i}{v_k} X_k.
$$

Completed columns of $XA$ are identity columns. The invariant also shows that the pivot equals the squared norm of the pivot row. A zero pivot therefore certifies singularity. The program guards division and uses the final success flag to zero the singular result. A solve returns the product with the total inverse. For nonsingular A this is the unique solution. All arithmetic is exact.

| Complete computation | Instructions including halt |
| --- | --- |
| [Inverse](Inverse.lean) | 48n³ + 23n² + 23n + 36 |
| [One right-hand side](SolveWork.lean) | 48n³ + 37n² + 27n + 41 |
| [Two right-hand sides, sharing one inverse](SolvePair.lean) | 48n³ + 51n² + 31n + 60 |
| [Row independence of an m by d table](Gram.lean) | 51 + 11dm + 23m + 27m² + 20m²d + 48m³ |

The [Gram test](Rank.lean) uses Mathlib's rank identity for $AA^\top$. The program builds the transpose and product, then reads the pivot success flag. [Rational versions](RationalMatrix.lean) use the same assembled instructions and budgets on the ordered rational RAM. The [rational product](RationalProduct.lean) and [paired solve](RationalPair.lean) also have callable proofs on live arrays. [Characteristic polynomial interpolation](../Discrepancy/GridWork.lean) uses the paired solve for the two components of Gaussian-rational samples.

### Solving a batch

[BatchSolve](BatchSolve.lean) takes two row-major tables, a square A and n × k right-hand sides B. It returns A⁻¹B and proves A(A⁻¹B) = B for a unit determinant. For singular A, Mathlib’s inverse convention gives zero. No nonsingularity test is promised in the output. The program accepts k = 0.

`Batch.prepare` prepares the inverse in scratch after the entire input, then copies it over the coefficient entries. The copy, register setup and reset are charged. This costs 48n³ + 30n² + 23n + 41. `Batch.query` then uses the ordinary [product](MatrixProduct.lean) at cost 4nk + 20n²k + 32, preserving both tables. Another query needs its new right-hand sides in place. The batch supplies all k columns as input. The uniform bound including halt is O(1 + n³ + nk(n+1)). [Tests](BatchChecks.lean) check a three-column instance and zero dimensions.

## Bilinear forms

Append a length-prefixed y to the matrix-vector input. [`Bilinear.compute`](Bilinear.lean) takes any verified kernel with the `MatVec` contract and computes yᵀAx. The product buffer starts after y. The dot product reuses the first cell of that buffer for the result. For zero rows it still needs one cell. All input cells are preserved, with no assumption about initial scratch contents.

| Uniform theorem | Instructions including halt | Work parameter |
| --- | --- | --- |
| [`dense_linear`](DenseBilinear.lean) | ≤ 9mn + 20m + 24 | m(n + 1) |
| [`sparse_linear`](SparseBilinear.lean) | ≤ 13m + 16z + 33 | m + z |

The width threshold uses the full encoded length. [The regression proofs](BilinearChecks.lean) cover zero rows, zero columns and a duplicate entry whose two contributions give 60.

## Reusable linear operators

[`Operator.Implements`](Operator.lean) relates a fixed block, stored cells, an ordinary linear map and a query-dependent time bound. Register 14 holds the row count. The other arguments are the column count in 2, the matrix base in 7, the vector base in 5 and the result base in 4. Registers 0 and 1 contain the corresponding word constants. These constants, the row count and registers 15 through 23 survive the call. `Implements.query_writes` confines every store to the result interval, even a store followed by restoration. Both inputs precede the output. Leave a cell after the matrix for the last row pointer and room for the one-past output pointer.

| Implementation | Persistent data | Block instructions |
| --- | --- | --- |
| [Identity](Operator.lean) | None | 7n + 3 |
| [Diagonal](Operator.lean) | One length-prefixed vector | 10n + 4 |
| [Dense](MatrixOperator.lean) | List of length-prefixed rows | m(9n + 11) + 7 |
| [Coordinate list](MatrixOperator.lean) | Three lists of z entries each | 4m + 16z + 15 |

[`invoke`](OperatorCall.lean) adds four register moves. `compose` prices the second call at the value actually produced by the first. `twoQueries` calls the same square operator twice and moves the first answer into the query buffer, for a total of T(x) + T(Ax) + 7n + 14. These are subroutine bounds before the enclosing program halts.

For one complete call, [`Operator.Application`](Application.lean) encodes the row count, the length-prefixed input vector and the operator cells prefixed by their length. The result follows the input. Add 11 instructions to the operator price for setup, output length and halt. `Application.work` separates work size from word width. The [graph operators](../GraphAlgorithms/README.md#stored-graph-operators) use this theorem.

[The query contract](OperatorService.lean) starts with the matrix and pointers in place. `Ready.put` shows that the request can be replaced without disturbing the matrix. The caller must pay to generate or copy a new request. A regression proof keeps a third value live through both calls.

## Compose operators and solve

Import [`MatrixAlgorithms.Operator.Plans`](Operator/Plans.lean) for [composition and queries](Tests/Composite.lean). Use [`MatrixAlgorithms.Solver.Richardson`](Solver/Richardson.lean) for [iteration](Tests/Iteration.lean). Start with `A.plan` for any existing operator family, including sparse factors and graph operators. [Plan](OperatorPlan.lean) keeps the storage, linear map, cost function and execution proof together. Each [operation](Operator/Algebra.lean) returns another plan. The operator expression determines the program. Dimensions, coefficients, stored matrices, query vectors and iteration counts are runtime inputs.

| Expression | Result on x | Charge in addition to children for m outputs |
| --- | --- | --- |
| `B.comp A` | B(Ax) | 7m + 60, charging B at Ax |
| `A.add B` | Ax + Bx | 10m + 59 |
| `A.scale` | c Ax | 8m + 26 |
| `A.shift` | Ax + c x | 25m + 88, including the identity |

[Plan.query_call](OperatorQuery.lean) accepts live memory. `Plan.query_run` includes the assembled setup, length store and halt for 14 extra instructions. Each nested call saves five words, restores the caller's arguments and reuses scratch after the intermediate vector. The input encoding includes one capacity word for temporary vectors. For the constructors here it is determined by the expression and dimensions. The caller supplies this metadata with the encoded instance. A custom plan must account for any work to prepare its representation. The width covers all address ranges, stack depth and program labels. The proofs allow arbitrary initial scratch contents.

[Solver](Solver/Richardson.lean) runs x ↦ x + η B(b − Ax) on the two plans. Use `Solver.diagonalProblem` with a diagonal preconditioner, `Solver.solve_eq` for the returned iterate and `Solver.convergence` for the conditional error estimate. The [loop proof](Solver/Loop.lean) establishes the live call. `Solver.solve_call` preserves the operator data and right-hand side, updates x in place and uses scratch after the input. `Solver.solve_run` charges the actual trajectory. For bounds T and U on each query, `Solver.solve_time` gives 23 + k(T + U + 21n + 33) through halt. `Solver.solve_work` gives the uniform asymptotic result. The minimum word width accounts separately for k, labels, input and workspace.

[Normal.op](NormalWork.lean) applies AᵀDA + μI using one rectangular coordinate list with z entries. [The transpose view](Adjoint.lean) swaps index pointers. [Sandwich](Sandwich.lean) shares the two views of A. The representation uses 3z + m + 11 cells. The bound with a diagonal preconditioner is 23 + k(21m + 67n + 32z + 282). `Normal.error` requires a solution and the stated contraction hypothesis. [The rectangular check](NormalChecks.lean) includes repeated coordinates.

## One product, two results

[`Shared.verified`](Shared.lean) returns the pair (‖Ax‖², Ax + y). The [input](OperatorInput.lean) contains length-prefixed x and y, then the matrix block prefixed by its cell count. The caller can keep the product in separate scratch or place it at the future sum. Both placements preserve the inputs. With reuse the output and scratch together need m + 2 cells. Separate scratch needs 2m + 2.

`Shared.once` exposes the actual setup, single invocation and final computation. For a product block costing M the total is at most M + 17m + 31 including halt. With dense rows this gives 9mn + 28m + 38, and with z stored coordinates it gives 21m + 16z + 46. [The assembled checks](SharedChecks.lean) verify (144, [17]) from two coincident entries and (0, []) for zero rows under either placement.

[Scalar clients](OperatorScalar.lean) use the same call to return yᵀAx or ‖Ax‖² while preserving Ax at a cost of at most M + 9m + 25 including halt.

## Richardson iteration

For the mathematical estimate alone use [`MatrixAlgorithms.Convergence`](Convergence.lean). The [diagonal example](Tests/Convergence.lean) derives a geometric rate with no machine hypotheses.

For a square matrix A, the [verified step](RichardsonStep.lean) computes

\[
x_{i+1}=x_i+\eta(b-Ax_i).
\]

The [input](RichardsonInput.lean) extends a dense instance with b, the rate η and an iteration count k. Each step computes the image, overwrites that scratch vector with the scaled residual, then adds it to the current iterate. Only these two vectors may change. The matrix and right-hand side remain available on every pass.

[`Richardson.solve_run`](RichardsonWork.lean) gives an instruction bound of **22 + k(9n² + 39n + 21)**, including setup and halt. `solve_uniform` uses a single program for all input dimensions and iteration counts. For a prescribed schedule k(n), `solve_work` gives O(1 + k(n)(n + 1)²). The iteration count remains an encoded input and must fit the word width. These theorems compute the requested iterate. [The shared convergence proof](Convergence.lean) supplies an error estimate under a contraction hypothesis. `Richardson.solve_approx` proves that the output of the assembled program satisfies that estimate within the same instruction budget.

[RichardsonChecks](RichardsonChecks.lean) verifies the unchanged result for zero iterations and two half steps on the scalar identity system. The latter returns 3 in at most 160 instructions.

## Preconditioned Richardson iteration

The [general program](PreconditionedWork.lean) applies two square operators at each step,

\[
x_{i+1}=x_i+\eta B(b-Ax_i).
\]

[The layout](PreconditionedInput.lean) contains the initial x, b and a length-prefixed A, followed by η, k and a length-prefixed B. Matrix lengths may differ. Each operator has its own memory slice, so even two unrelated coordinate lists can be used together. The iterate overwrites the entries of x. The other inputs survive. Reserve one cell after B for pointer arithmetic, then two vectors with reuse enabled or three with separate storage.

[The step](PreconditionedStep.lean) invokes A once, subtracts the result from b, invokes B once, then performs an [in-place scaled addition](Axpy.lean). With reuse enabled the residual replaces the image of A. [The loop proof](PreconditionedLoop.lean) records actual execution boundaries and establishes the same price for either placement. For iteration i let Mᵢ be the sum of the prices of A on xᵢ and B on b − Axᵢ. The bound including halt is

\[
23 + \sum_{i<k} (M_i + 21n + 23).
\]

The fixed 23 covers 20 setup instructions, two exit instructions and halt. The per-step 23 includes pointer moves, counter initialization inside the two local vector loops, their exits and the outer counter and control instructions. `envelope` accepts separate uniform price bounds along the actual trajectory. `solve_uniform` handles a runtime count and `solve_work` exports Frontier asymptotic complexity. `solve_approx` gives the Euclidean error bound for every solution and contraction factor satisfying the mathematical hypotheses. Neither is used by the machine.

For [diagonal preconditioning](Preconditioners.lean), the entries of B are supplied. With z stored coordinates, the bounds for the two placements are as follows.

| Operator | Instructions including halt | Upper bound on first address after scratch |
|---|---|---|
| Dense | 23 + k(9n² + 42n + 34) | n² + 7n + 9 |
| Coordinate list | 23 + k(35n + 16z + 42) | 6n + 3z + 11 |

`dense_bound` and `sparse_bound` give uniform Frontier complexity with constant 42 and sizes (k+1)(n²+n+1) and (k+1)(n+z+1). The iteration count must fit. [The regression](PreconditionedChecks.lean) uses two coincident unit entries, a diagonal of 1/2, right side 6, initial value 0 and rate 1. Both placements return [3] in at most 241 instructions for two steps.

## Box-constrained quadratic optimization

The [mathematics](BoxQuadratic.lean) and [machine interface](ProjectedWork.lean) have separate imports. For any stored square operator A, minimize $x^T A x/2-b^T x$ between coordinate bounds $l$ and $u$. Each pass computes

$$
x_{i+1}=\min(u,\max(l,x_i+(b-Ax_i)/L)).
$$

Supply a feasible initial vector, the box, A, b, a positive curvature bound L and a positive absolute objective tolerance ε. The [accuracy program](RequestedAccuracy.lean) computes $D^2=\sum_j(u_j-l_j)^2$, $1/L$ and $k=1+\lceil LD^2/(2\varepsilon)\rceil$ on the exact-real RAM. Its [conversion loop](StepCount.lean) advances field and word counters together. The input contains a zero word for that counter. No iteration schedule or minimizer is supplied.

For any competitor y in the box, `Box.convergence` bounds the last iterate's objective gap by $LD^2/(2k)$ when k is positive. It requires symmetry and $0\le v^T A v\le L v^T v$ for every v. The [assembled theorem](RequestedAccuracy.lean) `Problem.accurate` produces one feasible answer with objective at most that of **every** feasible competitor plus ε. The program does not test these hypotheses. Without them it still computes the prescribed iterate.

The input stores x, b and the operator, then L, the counter, the two bounds and ε. Vectors and operator data are length-prefixed. The result replaces x. Two scratch vectors follow ε. `Problem.Fits` accounts for the encoding, scratch, k and label addresses. `fits_some_width` proves this domain is nonempty. A single program per operator family works for every dimension, tolerance and admitted width.

| Operator | Bound through halt |
| --- | --- |
| Query cost at most T on the trajectory | 10n + 39 + k(T + 50n + 42) |
| Dense | 10n + 39 + k(9n² + 61n + 49) |
| Coordinate list with z entries | 10n + 39 + k(54n + 16z + 57) |
| Diagonal | 10n + 39 + k(60n + 46) |

[Update.repeat](Iteration.lean) charges each actual query. The [gradient step](Projected.lean) includes a 7n+3 identity copy of the residual. [Projection](Projection.lean) uses two in-place passes. [Problem.call](RequestedAccuracy.lean) works on an encoded prefix with arbitrary initial scratch contents. The [regressions](ProjectedChecks.lean) check opposite active faces and dimension zero at eight bits.

## Sparse factors

[An edit](SparseFactor.lean) adds a multiple of one coordinate to a different coordinate. The ordered list of edits acts by B. Its adjoint applies the list in reverse order with source and destination exchanged. [The two passes](FactorPass.lean) share a single coordinate list and update the vector in place. Unlike a sparse product, a source can already contain the result of a previous edit. `Kernel.scatterFold_spec` tracks the whole current vector through the traversal. For q edits, `forward` costs at most 16q + 3 and `backward` costs at most 18q + 3 before caller setup and halt.

[The correction](FactorCorrection.lean) computes Bᵀ D⁻¹ B in place for an ordered list of q edits and n pivots. [The stored operator](FactorOperator.lean) reads three length-prefixed arrays followed by a length-prefixed pivot vector. With pointers and dimensions supplied, `stored_spec` costs 34q + 13n + 26. The `SparseFactor.family` operator copies its input to the output first and costs 34q + 20n + 30. Both preserve factor storage and use total division when a pivot vanishes.

[The factored solver](FactorWork.lean) takes a coordinate matrix with z entries and a supplied factor. For runtime k the complete program costs at most 23 + k(45n + 16z + 34q + 68). `factored_bound` proves uniform logarithmic-word complexity with size (k+1)(n+z+q+1). The separate `energy_run` theorem assumes a symmetric matrix, a positive factor satisfying `Good`, initial iterate zero, rate one and k = 4p. For any solution the relative energy norm error is at most 2⁻ᵖ. [The assembled check](FactorChecks.lean) runs two dependent edits and returns [4, 9] under both placements. With zero pivots the result is [0, 0] and only the execution guarantee applies.

## Freivalds verification

Start with [`MatrixAlgorithms.Freivalds`](Freivalds.lean) for the probability law. [FreivaldsLaw](FreivaldsLaw.lean) connects this law to a supplied-tape execution and [an expected budget](Tests/Randomized.lean). Choose [FreivaldsSupply](FreivaldsSupply.lean) to include bit generation.

The [input](FreivaldsInput.lean) supplies n, trial cap k, three square matrices as lists of rows, and a length-prefixed Boolean tape of at least kn bits. [The verifier](FreivaldsWork.lean) returns true if every attempted check passes. It converts n words to real entries of x, computes Bx and A(Bx), replaces Bx by Cx, and checks the squared distance. It stops at the first mismatch. The matrices and the tape are preserved. Zero trials accept in exactly 20 instructions through halt.

For r executed trials the program uses rn bits and takes at most 20 + r(27n² + 51n + 53) instructions through halt. [The proof](FreivaldsLaw.lean) covers all supplied tapes. Equal products always pass. For a false product under the uniform law, acceptance has probability at most 2⁻ᵏ and the expected budget is at most 20 + 2(27n² + 51n + 53). Generating a full fair tape is charged separately by [RAMLib](../RAMLib/Tape.lean). [Regression checks](FreivaldsChecks.lean) cover a one-cell mismatch, early exit and empty matrices.

[Freivalds.supplied](FreivaldsSupply.lean) links [the supplier](../RAMLib/SharedTape.lean) and the verifier. The WordRAM starts with a zero register and kn in cell zero, spends at most 6kn + 7 instructions and uses at most kn one-bit queries. The exact-real RAM starts with zero registers and the encoded matrix prefix. Its word port exposes the same final buffer immediately after that prefix, including the length cell, with words tagged as words. This is a two-machine shared-memory convention. A machine with separate memories would require a paid transfer. The theorem proves the output law and both executions on every supported run. Early rejection saves verifier work. The expected bound in `expected_supplied` also charges generation of the entire tape.

## Verification

```sh
lake build MatrixAlgorithms
lake env lean --run Replay.lean MatrixAlgorithms
```

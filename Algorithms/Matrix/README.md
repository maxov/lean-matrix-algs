# Matrix kernels and operators

`import Algorithms.Matrix` provides verified linear algebra on CSLib Frontier's exact-real RAM. The matrix kernels use fixed 24-register programs across all dimensions and all admitted word widths. The [common layout](Core/Memory.lean) uses Frontier's product and length-prefixed list encodings.

For focused imports, see the [topic index](../../docs/TOPICS.md#vectors-and-order-statistics). Start with [Vector.Basic](Vector/Theory.lean), [COO.Basic](Sparse/MulVec/Theory.lean), [Dense.Basic](Dense/Theory.lean) or [Elimination.Basic](Elimination/Theory.lean) for the mathematical functions. Open `MatrixAlgorithms`. Choose [Operator.Plans](Operator/Plans.lean) to compose operators or [Plans.Richardson](../Solvers/Richardson/Program.lean) to iterate them.

## Source map

| Task | Where to look |
|---|---|
| Find a formula | [Math](Theory.lean) collects pure imports. [Types](Core/Theory/Types.lean) fixes the vector convention. [Core](Core/) contains common memory layouts. |
| Process a vector | [Vector](Vector/) covers binary kernels, scalar compilation, reductions and pipelines. [Indexed](Indexed/) handles gathers and scatter-adds. [Order](Order/) handles sorting and medians. |
| Reuse data across iterations | [Workspace](Workspace/) stores vectors and packed matrices on disjoint pages. It provides [operator calls](Workspace/Operator.lean), [pointwise updates](Workspace/Pointwise.lean), [counted loops](Workspace/Counter.lean) and [vector output](Workspace/Return.lean). |
| Choose a matrix layout | Use [COO](Sparse/) for coordinate lists, [Dense](Dense/) for length-prefixed rows or [RowMajor](RowMajor/) for one contiguous table. |
| Separate a matrix | [Separation](Separation/) checks positive semidefiniteness over the reals and returns a rational negative witness. The [binary implementation](Separation/Binary/Work.lean) uses a uniform multitape machine. |
| Compare bit costs | [DotProduct](DotProduct/) compares a streaming tape algorithm with a compiled RAM program. |
| Estimate a trace | [Dense.SampleTrace](RowMajor/SampleTrace.lean) proves unbiased estimation from a single uniformly chosen diagonal entry, including rejection, random generation and halt. |
| Compose and query | [Operator](Operator/) contains [leaf families](Operator/Family.lean), [plans](Operator/Plans.lean) and a persistent [service](Operator/Service.lean). The [internal modules](Operator/Internal/) implement register and stack conventions. |
| Solve a system | [Elimination](Elimination/) has inverse, solve, rank and batches. [Rational](Rational/) transports the relevant kernels to ℚ. |
| Iterate | Choose [iteration on plans](../Solvers/Richardson/) or the [dedicated dense solver](../Solvers/Richardson/Dense/). [Preconditioned](../Solvers/Preconditioning/) controls buffer reuse, [Factor](../Solvers/Factorization/) uses supplied sparse factors, and [Projected](../Solvers/ProjectedGradient/) solves a box-constrained problem. |
| Reduce dimension | [Johnson–Lindenstrauss](JohnsonLindenstrauss/) gives a simultaneous sign projection bound and a dense projection kernel. |
| Check a product | [Freivalds](Freivalds/) moves from [pure soundness](Freivalds/Theory.lean) to a [supplied tape](Freivalds/Law.lean) and a [paid bit generator](Freivalds/Supply.lean). |

[Mathematics](Theory.lean) · [Public root](../Matrix.lean) · [Tests](../../Tests/Matrix/) · [Project index](../../docs/TOPICS.md)

## Random sign projections

[JL.simultaneous_le](JohnsonLindenstrauss/Theory.lean) bounds the failure
probability by δ for q fixed vectors using one table of independent signs
with at least max(1, ⌈8 log(2q/δ)/ε²⌉) rows, for 0 < ε ≤ 1 and δ > 0.
The estimate is on squared norms. For distances, use
`JL.pairwise` on differences. Divide the projected squared norm by the
row count to avoid storing a square-root normalization.

[JL.project_run](JohnsonLindenstrauss/Execution.lean) takes an encoded
k by n sign matrix of field values and one vector. It returns the
unnormalized projections in at most k(9n+11)+16 instructions including
halt. `project_family` uses the same randomness across calls. The
encoded table is supplied to these programs. Generating its kn random
bits and converting them to field entries are separate costs.

[JL.project_random](JohnsonLindenstrauss/Generated.lean) fills the
coefficient buffer with kn fair bits and converts it in place. It projects
one length-n vector in at most 30kn+4k+27 instructions and leaves both
the input and coefficient table in memory.

[JL.Batch.project_all](JohnsonLindenstrauss/Batch.lean) reads m points as
rows and a requested output dimension k. Choose k ≥ `JL.rows (m^2) ε δ`.
One run returns an m by k table. Except with probability at most δ, for
every pair the squared row distance divided by k agrees with the input
squared distance to relative error ε. The budget is 20mkn+4mk+16nk+55
instructions and nk one-bit queries, including both halts on the shared
word-buffer model. The source starts with its base and count metadata.
The fixed consumer computes its own offsets. The program needs logarithmic
address width, including the product counter mkn. [Tests](../../Tests/Matrix/JohnsonLindenstrauss.lean)
cover a zero-dimensional vector and an entire batch using 448 bits.

[JL.Batch.Fixed.project_all](JohnsonLindenstrauss/Fixed.lean) starts with
only the table and k. One fixed 24-register online program computes the
buffer address and length, generates the signs in place, multiplies and
returns the projected table. Its budget T is 20mkn+4mk+25nk+67
instructions, including the private source calls and final halt. Every
clock uses at most nk fair-bit queries. The peak is at most nk+mk+15
changed cells across both memories, including every transient write. The law holds for the entire table,
with zero additional timeout loss.

[JL.Batch.Automatic.project_all](JohnsonLindenstrauss/Automatic.lean) takes the
same table followed by the field values ε and δ. It computes the first
positive k satisfying δ(1+ε²/8)ᵏ ≥ 2m². This adds 4k+18 instructions,
including the final dimension write. The output header carries k. The
[dimension proof](JohnsonLindenstrauss/Theory/Dimension.lean) bounds k
between `JL.rows (m^2) ε δ` and max(1, ⌈9 log(2m²/δ)/ε²⌉) for m > 0.
An empty point cloud gets k = 1.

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

[Vector.Arithmetic](Vector/Arithmetic.lean) proves `add_work`, `diagonal_work`, `scale_work` and `dot_work` as `RealComputableInO` theorems with size n and bound O(n + 1). The corresponding `_time` theorems count structured blocks. The final halt adds one instruction. [Tests.Matrix.Vector.Arithmetic](../../Tests/Matrix/Vector/Arithmetic.lean) instantiates all four assembled programs on empty inputs. [Lower bounds](Vector/LowerBound.lean) rule out zero-cost programs for dot product and addition with these encodings.

[Vector.Pointwise](Vector/Pointwise.lean) proves that any store-free scalar block satisfying `Kernel.Binary` at cost b gives a vector operation costing at most (b + 9)n + 9, including halt. The result replaces the first operand. Division and [reciprocals](Vector/Reciprocal.lean) agree with Mathlib even at a zero denominator. The reciprocal kernel can also write to separate storage.

[`Vector.reducePair_time`](Vector/Arithmetic.lean) sums the results of a scalar operation across two vectors. A scalar block of cost b gives (b + 8)n + 11 including halt. Multiplication gives the dot product. The [flow energy proof](../Graph/Energy/Flow.lean) uses two multiplications.

[Vector.Fold](Vector/Fold.lean) uses the same scalar proof for `List.foldl f 0`. It loads the next entry into register 9 and keeps the accumulator in register 8. The measured kernel costs (b + 5)n + 4. Setup, output and halt add five steps. The [order check](../../Tests/Matrix/Vector/Arithmetic.lean) runs `fun u v => v - u` on [7, 2] and returns −5.

[Vector.Composition](Vector/Composition.lean) proves the exact time on any memory starting with the encoded pair. `add_step` preserves the second operand, so the second addition needs no further pointer setup. `square_spec` reads each entry once.

[Vector.Update](Vector/Update.lean) proves the in-place loop by tracking the completed prefix. [Vector.Kernel](Vector/Kernel.lean) uses that rule for addition, reverse subtraction, diagonal multiplication and scaling. Either input to `zip_spec` can overlap the destination when each write leaves all future reads intact. [Vector.Dot](Vector/Dot.lean) preserves all memory. Each kernel documents the registers it preserves so that callers can keep other values live.

## Compile a scalar expression

[Vector.Reduction](Vector/Reduction.lean) connects a scalar proof to a live call and a uniform algorithm. Here is a complete client.

```lean
import Algorithms.Matrix.Vector.Reduction
open MatrixAlgorithms Cslib.GenericRAM.Algebraic

noncomputable def loss : Scalar (fun x y => (x-y)^2) := by compile_scalar

example : RealComputableInO Vector.squaredDistance (· + 1) Vector.PairInput.n :=
  loss.sum_work

example (n : ℕ) : loss.steps n = 10*n+11 := rfl
```

The [compiler](Vector/Scalar.lean) constructs a proof-carrying program by composing operations on an accumulator. Start from either argument, negate or square it, or combine the accumulator with the second argument using addition, subtraction, multiplication, total division, minimum or maximum. A product with the square of the second argument uses two multiplications by associativity. This grammar keeps the second argument live. General expression trees with two independently computed subexpressions need a separate implementation.

For a scalar cost b, [`sum_call`](Vector/Reduction.lean) reads two live vectors in at most (b+8)n+4 instructions, preserving memory. `sum_run` adds setup, output and halt to obtain (b+8)n+11. `sum_work` chooses a sufficient logarithmic width using the compiled code size. `zip_work` instead returns all pointwise results. Dot product costs 9n+11. Squared distance and weighted squares each cost 10n+11. [Tests](../../Tests/Matrix/Vector/Reductions.lean) include nested operations and a zero denominator.

### Compose passes or fuse them

The [client tutorial](../../Tests/Matrix/Tutorial.lean) compiles (x − y)²y². [Vector.Pipeline](Vector/Pipeline.lean) also produces this sum by materializing the squared differences in place, then summing their products with y². `Pipeline.fusion` proves equality and a reduction of 9n + 3 in the bound for any compatible scalar pair. For this example the bounds are 12n + 11 and 21n + 14. [Vector.StoredPair](Vector/StoredPair.lean) also exports the intermediate pair in its original encoding and reloads it in five instructions. The [two-entry check](../../Tests/Matrix/Vector/Pipeline.lean) verifies the value 13 within 35, 56 and 61 instructions respectively through halt. These are proved instruction bounds, independent of Lean elaboration speed.

## Indexed operations and reductions

| Function | Encoded input | Output | Instructions including halt |
| --- | --- | --- | --- |
| `Indexed.gathered` | m indices, vector | Gathered values replace the index list | ≤ 9m + 10 |
| [`Indexed.weighted_work`](Indexed/WeightedScatter.lean) | m contributions, m indices, destination length n | Newly initialized vector | 4n + 11m + 18 |
| `Indexed.updated` | m contributions, m indices, vector | Vector updated in place | ≤ 11m + 12 |
| `List.sum` | List of n reals | One real at address zero | ≤ 6n + 9 |
| `Extrema.minimum`, `Extrema.maximum` | Nonempty vector of length n | An extremal value at address zero | ≤ 7n + 2 |

[ColumnCounts.spec](Indexed/ColumnCounts.lean) counts occurrences of one label in every column of a row-major table. The count takes $4n+13kn+7$ instructions on $k$ rows and $n$ columns.

[Kernel.histogram_spec and Kernel.gatherSum_spec](Indexed/Reduce.lean) use resident arrays with independent base addresses. For $z$ entries and $n$ buckets, counting takes $4n+10z+7$ instructions. Summing values gathered by a second index array takes $4n+13z+7$. Both routines clear the destination and write only inside it.

Each list has its own length word. [Indexed.GatherScatter](Indexed/GatherScatter.lean) proves both bounds in the number of requests, including repeated indices. Gather reads each index before overwriting it. The [kernel](Indexed/Kernel.lean) can also write to a separate destination. [Indexed.Scatter](Indexed/Scatter.lean) reads the **current** destination for each addition, so duplicates accumulate. The [checks](../../Tests/Matrix/Vector/Indexed.lean) include the case of a full 256-cell address space with no updates.

[Vector.Total](Vector/Total.lean) and [Vector.Dot](Vector/Dot.lean) use the same read-only reduction loop. Its element block must preserve the accumulator in register 11. The program charges for evaluating an element, adding it, advancing the counter, the loop test and the back jump.

[Vector.Extrema](Vector/Extrema.lean) reads the first element, then makes n − 1 comparisons. The kernel proves `IsLeast` or `IsGreatest` of the input range. The public theorems compute its infimum or supremum. Both use the same header, final store and halt convention as the list sum.

## Sorting scores

[`Tournament.work`](Order/Sort.lean) takes a length-prefixed list of n real keys. It returns two length-prefixed lists of indices, a permutation in nondecreasing key order and its inverse. [The tournament](Order/Theory/Tournament.lean) stores indices with n as the exhausted marker. [Matches](Order/TournamentMatch.lean) check for that marker before reading either key. The [build](Order/TournamentBuild.lean) initializes all leaves and plays internal matches in descending order. Each [extraction](Order/TournamentExtract.lean) records both ranks before [repairing](Order/TournamentSort.lean) the path to the root.

`Tournament.run` provides one answer across all admissible widths. It costs at most 24 + 59n + 19n⌊log₂ n⌋ instructions through halt. It permits ties and empty input. For use inside another program, `Tournament.sort_spec` reads from an arbitrary base, allows dirty output and scratch, and preserves memory outside the two arrays and tree.

[Row medians](Order/MedianWork.lean) apply the sort to each row of a dense table and return the entry at zero-based index ⌊n/2⌋, or zero on an empty row. For m rows the total is at most 16 + m(`sortTime n` + 12) through halt. [The callable version](Order/MedianTail.lean) works with a table already in memory.

## Sparse matrices

For a single product, follow the [guided example](../../docs/NAVIGATION.md#follow-one-matrix-operation).
[Representation](Sparse/Representation.lean) supplies the array and pointer
invariants shared with other kernels. [MulVec](Sparse/MulVec.lean) exposes
the assembled operation as `Matrix.Sparse.mulVec` with separate correctness,
execution and work theorems.

[`COO.mulVec_work`](Sparse/MulVec.lean) proves O(m + z + 1) time for an m by n matrix with z stored entries. `COO.mulVec_exact` proves exactly **4m + 16z + 25** instructions including halt. [The encoding](Sparse/Encoding.lean) contains three length-prefixed arrays of row indices, column indices and weights, then the row count and the length-prefixed vector. The word width accounts for this entire layout and the output, even when n is much larger than z.

[The live call](../../Tests/Matrix/Product/LiveProduct.lean) takes exactly 4m + 16z + 24 instructions before halt. `COO.mulVec_time` specializes to initialized input. Use [`COO.mulVec_run`](../../Tests/Matrix/Product/Sparse.lean) for an assembled execution. [The kernel](Sparse/MulVec/Kernel.lean) initializes m zeros, then adds one product to the current output per stored entry. `Arrays.swap` gives a transpose view without moving cells. [The checks](../../Tests/Matrix/Product/SparseCases.lean) verify two products with the same coordinate and a matrix with no columns.

[`COO.transpose_work`](Sparse/Transpose.lean) materializes the transpose in **21z + 49** instructions or fewer, including halt. [Forward copy](Core/Copy.lean) moves each array together with its length word. The program reads the two dimension words and writes them in reverse order. The result occupies 3z + 5 cells immediately after the original table. Both tables remain available.

## Rectangular matrices

[`Dense.mulVec_run`](Dense/MulVec.lean) computes Mathlib's `A.mulVec x` for an m by n matrix in at most **m(9n + 11) + 16** instructions including halt. [The input](Dense/Input.lean) is the vector followed by a list of rows. Its length N is n + 2 + m(n + 1), including the length words. The input remains intact and the output occupies m + 1 cells immediately after it. The [kernel](Dense/Kernel.lean) checks the final row pointer increment even on the last iteration.

[`Dense.mulVec_work`](../../Tests/Matrix/Product/Dense.lean) proves O(N + 1) time for all fitting inputs at Frontier's logarithmic width threshold. That threshold guarantees room for scratch. [Tests.Matrix.Product.DenseCases](../../Tests/Matrix/Product/DenseCases.lean) checks the assembled program on a 0 by 3 matrix and a 2 by 0 matrix.

## Row-major matrices

[The contiguous layout](RowMajor/Layout.lean) stores m and n followed by the length-prefixed [row-major enumeration](RowMajor/Theory.lean). Mathlib’s `finProdFinEquiv` gives the correspondence between each (i, j) and its position j + ni. Keeping both dimensions distinguishes matrices with empty data but different shapes.

| Function | Instructions including halt | Result |
| --- | --- | --- |
| [`Dense.sum`](RowMajor/Arithmetic.lean) | ≤ 10mn + 10 | Sum in the first matrix |
| [`Dense.scale`](RowMajor/Arithmetic.lean) | ≤ 8mn + 10 | Scaled matrix in place |
| [`Dense.transpose`](RowMajor/Transpose.lean) | ≤ 11mn + 20 | New table after the input |
| [`Dense.mul`](RowMajor/Product.lean) | ≤ 20mkn + 4mk + 33 | New m by k table after the two inputs |
| [`Matrix.trace`](RowMajor/Trace.lean) | ≤ 8n + 9 | Scalar at address zero |

The second operand of addition is a length-prefixed vector with the same shape as the first matrix. For scaling, the scalar follows the first matrix. The trace theorem uses the square restriction of the same encoding and reads just the n diagonal entries after setup.

For multiplication, two tables of shapes m by n and n by k are stored consecutively. [The product kernel](RowMajor/ProductKernel.lean) initializes mk zeros, then adds mkn contributions. `Dense.Product.mul_work` charges mk(n + 1) plus constant work. The logarithmic width accommodates both inputs, the output and the contribution count. [The checks](../../Tests/Matrix/Product/RowMajor.lean) include a 2 by 0 times 0 by 2 product that must write four zeros.

## Ordered-field elimination

[Gauss–Jordan](Elimination/Theory/GaussJordan.lean) starts at X = Aᵀ and computes one column of XA at each step. The [reduction invariant](Elimination/Theory/Kernel.lean) shows that a zero pivot certifies singularity. `Elimination.gaussJordan_eq` includes singular and zero-dimensional matrices. The executable function works over ordered fields, including the rationals. `Elimination.solve_map` transports a nonsingular solve through a field embedding. These results have no machine dependencies.

### Inverse, solve and rank

[Checked inversion](Elimination/CheckedInverse.lean) initializes $X=A^\top$ and maintains the left block $XA$ implicitly. At pivot k it forms just the current column v and writes each updated row to a second buffer before copying back.

$$
X_i \gets X_i+\frac{\delta_{ik}-v_i}{v_k} X_k.
$$

Completed columns of $XA$ are identity columns. The invariant also shows that the pivot equals the squared norm of the pivot row. A zero pivot therefore certifies singularity. The program guards division and uses the final success flag to zero the singular result. A solve returns the product with the total inverse. For nonsingular A this is the unique solution. All arithmetic is exact.

| Complete computation | Instructions including halt |
| --- | --- |
| [Elimination.Inverse](Elimination/Inverse.lean) | 48n³ + 23n² + 23n + 36 |
| [One right-hand side](Elimination/SolveWork.lean) | 48n³ + 37n² + 27n + 41 |
| [Two right-hand sides, sharing one inverse](Elimination/SolvePair.lean) | 48n³ + 51n² + 31n + 60 |
| [Row independence of an m by d table](Elimination/Gram.lean) | 51 + 11dm + 23m + 27m² + 20m²d + 48m³ |

The [Gram test](Elimination/Theory/Rank.lean) uses Mathlib's rank identity for $AA^\top$. The program builds the transpose and product, then reads the pivot success flag. [Rational versions](Rational/Matrix.lean) use the same assembled instructions and budgets on the ordered rational RAM. The [rational product](Rational/Product.lean) and [paired solve](Rational/Pair.lean) also have callable proofs on live arrays. [Characteristic polynomial interpolation](../../Applications/Discrepancy/Gaussian/Interpolation/Work.lean) uses the paired solve for the two components of Gaussian-rational samples.

### Solving a batch

[Elimination.BatchSolve](Elimination/BatchSolve.lean) takes two row-major tables, a square A and n × k right-hand sides B. It returns A⁻¹B and proves A(A⁻¹B) = B for a unit determinant. For singular A, Mathlib’s inverse convention gives zero. No nonsingularity test is promised in the output. The program accepts k = 0.

`Batch.prepare` prepares the inverse in scratch after the entire input, then copies it over the coefficient entries. The copy, register setup and reset are charged. This costs 48n³ + 30n² + 23n + 41. `Batch.query` then uses the ordinary [product](RowMajor/Product.lean) at cost 4nk + 20n²k + 32, preserving both tables. Another query needs its new right-hand sides in place. The batch supplies all k columns as input. The uniform bound including halt is O(1 + n³ + nk(n+1)). [Tests](../../Tests/Matrix/Elimination/Batch.lean) check a three-column instance and zero dimensions.

## Bilinear forms

Append a length-prefixed y to the matrix-vector input. [`Bilinear.compute`](Operator/Bilinear.lean) takes any verified kernel with the `MatVec` contract and computes yᵀAx. The product buffer starts after y. The dot product reuses the first cell of that buffer for the result. For zero rows it still needs one cell. All input cells are preserved, with no assumption about initial scratch contents.

| Uniform theorem | Instructions including halt | Work parameter |
| --- | --- | --- |
| [`dense_linear`](Dense/Bilinear.lean) | ≤ 9mn + 20m + 24 | m(n + 1) |
| [`sparse_linear`](Sparse/Bilinear.lean) | ≤ 13m + 16z + 33 | m + z |

The width threshold uses the full encoded length. [The regression proofs](../../Tests/Matrix/Product/Bilinear.lean) cover zero rows, zero columns and a duplicate entry whose two contributions give 60.

## Reusable linear operators

[`Operator.Implements`](Operator/Basic.lean) relates a fixed block, stored cells, an ordinary linear map and a query-dependent time bound. Register 14 holds the row count. The other arguments are the column count in 2, the matrix base in 7, the vector base in 5 and the result base in 4. Registers 0 and 1 contain the corresponding word constants. These constants, the row count and registers 15 through 23 survive the call. `Implements.query_writes` confines every store to the result interval, even a store followed by restoration. Both inputs precede the output. Leave a cell after the matrix for the last row pointer and room for the one-past output pointer.

| Implementation | Persistent data | Block instructions |
| --- | --- | --- |
| [Identity](Operator/Basic.lean) | None | 7n + 3 |
| [Diagonal](Operator/Basic.lean) | One length-prefixed vector | 10n + 4 |
| [Dense](Operator/Matrices.lean) | List of length-prefixed rows | m(9n + 11) + 7 |
| [Coordinate list](Operator/Matrices.lean) | Three lists of z entries each | 4m + 16z + 15 |

[`invoke`](Operator/Call.lean) adds four register moves. `compose` prices the second call at the value actually produced by the first. `twoQueries` calls the same square operator twice and moves the first answer into the query buffer, for a total of T(x) + T(Ax) + 7n + 14. These are subroutine bounds before the enclosing program halts.

For one complete call, [`Operator.Application`](Operator/Application.lean) encodes the row count, the length-prefixed input vector and the operator cells prefixed by their length. The result follows the input. Add 11 instructions to the operator price for setup, output length and halt. `Application.work` separates work size from word width. The [graph operators](../Graph/README.md#stored-graph-operators) use this theorem.

[The query contract](Operator/Service.lean) starts with the matrix and pointers in place. `Ready.put` shows that the request can be replaced without disturbing the matrix. The caller must pay to generate or copy a new request. A regression proof keeps a third value live through both calls.

## Compose operators and solve

See the [linear solver guide](../Solvers/README.md) for iteration bounds, preconditioning, sparse factors and projection.

Import [`Algorithms.Matrix.Operator.Plans`](Operator/Plans.lean) for [composition and queries](../../Tests/Matrix/Operator/Composite.lean). Use [`Algorithms.Solvers.Richardson.Program`](../Solvers/Richardson/Program.lean) for [iteration](../../Tests/Solvers/Iteration.lean). Start with `A.plan` for any existing operator family, including sparse factors and graph operators. [Plan](Operator/Plan.lean) keeps the storage, linear map, cost function and execution proof together. Each [operation](Operator/Algebra.lean) returns another plan. The operator expression determines the program. Dimensions, coefficients, stored matrices, query vectors and iteration counts are runtime inputs.

| Expression | Result on x | Charge in addition to children for m outputs |
| --- | --- | --- |
| `B.comp A` | B(Ax) | 7m + 60, charging B at Ax |
| `A.add B` | Ax + Bx | 10m + 59 |
| `A.scale` | c Ax | 8m + 26 |
| `A.shift` | Ax + c x | 25m + 88, including the identity |

[Plan.query_call](Operator/Query.lean) accepts live memory. `Plan.query_run` includes the assembled setup, length store and halt for 14 extra instructions. Each nested call saves five words, restores the caller's arguments and reuses scratch after the intermediate vector. The input encoding includes one capacity word for temporary vectors. For the constructors here it is determined by the expression and dimensions. The caller supplies this metadata with the encoded instance. A custom plan must account for any work to prepare its representation. The width covers all address ranges, stack depth and program labels. The proofs allow arbitrary initial scratch contents.

[Solver](../Solvers/Richardson/Program.lean) runs x ↦ x + η B(b − Ax) on the two plans. Use `Solver.diagonalProblem` with a diagonal preconditioner, `Solver.solve_eq` for the returned iterate and `Solver.convergence` for the conditional error estimate. The [loop proof](../Solvers/Richardson/Loop.lean) establishes the live call. `Solver.solve_call` preserves the operator data and right-hand side, updates x in place and uses scratch after the input. `Solver.solve_run` charges the actual trajectory. For bounds T and U on each query, `Solver.solve_time` gives 23 + k(T + U + 21n + 33) through halt. `Solver.solve_work` gives the uniform asymptotic result. The minimum word width accounts separately for k, labels, input and workspace.

[Normal.op](../Solvers/Richardson/NormalWork.lean) applies AᵀDA + μI using one rectangular coordinate list with z entries. [The transpose view](Operator/Adjoint.lean) selects the index pointers during setup. [Workspace.adjoint_spec](Workspace/Operator.lean) reads the same resident page as a forward call. [Operator.Sandwich](Operator/Sandwich.lean) shares the two views of A. The representation uses 3z + m + 11 cells. The bound with a diagonal preconditioner is 23 + k(21m + 67n + 32z + 282). `Normal.error` requires a solution and the stated contraction hypothesis. [The rectangular check](../../Tests/Solvers/Normal.lean) includes repeated coordinates.

## One product, two results

[`Shared.verified`](Operator/Shared.lean) returns the pair (‖Ax‖², Ax + y). The [input](Operator/Input.lean) contains length-prefixed x and y, then the matrix block prefixed by its cell count. The caller can keep the product in separate scratch or place it at the future sum. Both placements preserve the inputs. With reuse the output and scratch together need m + 2 cells. Separate scratch needs 2m + 2.

`Shared.once` exposes the actual setup, single invocation and final computation. For a product block costing M the total is at most M + 17m + 31 including halt. With dense rows this gives 9mn + 28m + 38, and with z stored coordinates it gives 21m + 16z + 46. [The assembled checks](../../Tests/Matrix/Operator/Shared.lean) verify (144, [17]) from two coincident entries and (0, []) for zero rows under either placement.

[Scalar clients](Operator/Scalar.lean) use the same call to return yᵀAx or ‖Ax‖² while preserving Ax at a cost of at most M + 9m + 25 including halt.

## Freivalds verification

Start with [`Algorithms.Matrix.Freivalds.Theory`](Freivalds/Theory.lean) for the probability law. [Freivalds.Law](Freivalds/Law.lean) connects this law to a supplied-tape execution and [an expected budget](../../Tests/Matrix/Randomized.lean). Choose [Freivalds.Supply](Freivalds/Supply.lean) to include bit generation.

The [input](Freivalds/Input.lean) supplies n, trial cap k, three square matrices as lists of rows, and a length-prefixed Boolean tape of at least kn bits. [The verifier](Freivalds/Work.lean) returns true if every attempted check passes. It converts n words to real entries of x, computes Bx and A(Bx), replaces Bx by Cx, and checks the squared distance. It stops at the first mismatch. The matrices and the tape are preserved. Zero trials accept in exactly 20 instructions through halt.

For r executed trials the program uses rn bits and takes at most 20 + r(27n² + 51n + 53) instructions through halt. [The proof](Freivalds/Law.lean) covers all supplied tapes. Equal products always pass. For a false product under the uniform law, acceptance has probability at most 2⁻ᵏ and the expected budget is at most 20 + 2(27n² + 51n + 53). Generating a full fair tape is charged separately by [Computation](../../Computation/Random/Sampling/Tape.lean). [Regression checks](../../Tests/Matrix/Freivalds.lean) cover a one-cell mismatch, early exit and empty matrices.

[Freivalds.supplied](Freivalds/Supply.lean) links [the supplier](../../Computation/Random/Sampling/SharedTape.lean) and the verifier. The WordRAM starts with a zero register and kn in cell zero, spends at most 6kn + 7 instructions and uses at most kn one-bit queries. The exact-real RAM starts with zero registers and the encoded matrix prefix. Its word port exposes the same final buffer immediately after that prefix, including the length cell, with words tagged as words. This is a two-machine shared-memory convention. A machine with separate memories would require a paid transfer. The theorem proves the output law and both executions on every supported run. Early rejection saves verifier work. The expected bound in `expected_supplied` also charges generation of the entire tape.

## Verification

```sh
lake build Matrix
lake env lean --run Replay.lean Matrix
```

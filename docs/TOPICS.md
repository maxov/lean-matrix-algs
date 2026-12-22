# Topic index

[Pure results](#mathematics) · [Vectors](#vectors-and-order-statistics) · [Matrices](#matrix-operations) · [Operators](#operator-queries) · [Solvers](#linear-systems-and-optimization) · [Randomness](#randomized-verification) · [Graphs](#graph-algorithms) · [Cut](#sparsest-cut) · [Signing](#matrix-discrepancy) · [Bits](#bit-complexity) · [RAM](#machine-proofs)

Copy the **full import** in the first column. Use the namespace given
above each table, or look up the [mathematics namespaces](../AlgorithmMath/README.md#source-map).
The declaration names are stable across the library split. Try the sparse product in a file of its own.

```lean
import MatrixKernels.COO.MulVec
open MatrixAlgorithms

#check COO.mulVec_run
#check COO.mulVec_work
```

Run `lake env lean File.lean` from the project root. The [guide checker](../scripts/check-tutorials.py)
checks the second column against each import in isolation. Follow the
client links for proofs that use the results.

Costs below are **upper bounds through halt** unless marked exact, block,
expected or conditional. Field operations have unit cost. Each program assumes
its specified encoding, enough word width for labels and workspace, and
fitting input cells where requested. A bound on steps need not cover every
address. See [how to read a guarantee](DEPENDENCIES.md#reading-a-guarantee).

## Mathematics

Use `AlgorithmMath` or a subject import to work across topics without the machine models. The
[audit](../Audit.lean) checks this property for the full import closure.
Choose an individual module below for a smaller dependency tree.

| Import | Try with `#check` | Scope |
|---|---|---|
| [AlgorithmMath.Foundations](../AlgorithmMath/Foundations.lean) | `TailRec.amortized`, `Tape.mean_le_two` | Termination, amortization and finite tape laws |
| [AlgorithmMath.Matrix](../AlgorithmMath/Matrix.lean) | `COO.mul_apply`, `Richardson.convergence`, `Freivalds.sound` | Products, elimination, iteration, verification |
| [AlgorithmMath.Graph](../AlgorithmMath/Graph.lean) | `Graph.energy_eq`, `Cut.energy_eq_capacity` | Graphs, electrical responses, smoothing, elimination |
| [AlgorithmMath.Bits](../AlgorithmMath/Bits.lean) | `Fraction.growth_bits`, `IntegerDot.fits` | Rational growth and signed arithmetic |
| [AlgorithmMath.Discrepancy](../AlgorithmMath/Discrepancy.lean) | `signing_operatorNorm`, `Algorithm.Input.round_correct` | Signing, directions and search counts |
| [AlgorithmMath.UniformCut](../AlgorithmMath/UniformCut.lean) | `RAM.Improve.correct`, `Work.measured` | Local search and conditional work estimates |
| [AlgorithmMath.NonuniformCut](../AlgorithmMath/NonuniformCut.lean) | `graph_integrality_gap`, `rounding_reduction` | Relaxation, embedding and conditional rounding |

### Focused mathematics

Use the full import printed in the first column.

| Import | Try with `#check` | Statement and hypotheses |
|---|---|---|
| [AlgorithmMath.Matrix.Vector.Basic](../AlgorithmMath/Matrix/Vector/Basic.lean) | `Vector.inner`, `Vector.squaredDistance_eq`, `Vector.weightedSquares` | Finite sums on two real vectors of common length, including zero. |
| [AlgorithmMath.Matrix.Dense.Basic](../AlgorithmMath/Matrix/Dense/Basic.lean) | `Dense.mulVec_eq` | Rectangular product as a list of row dot products. |
| [AlgorithmMath.Matrix.COO.Basic](../AlgorithmMath/Matrix/COO/Basic.lean) | `COO.mul_apply`, `COO.matrix_swap` | Sum stored contributions, or transpose by swapping row and column indices. |
| [AlgorithmMath.Matrix.RowMajor.Basic](../AlgorithmMath/Matrix/RowMajor/Basic.lean) | `Dense.flat_apply`, `Dense.mul` | Row-major indexing and multiplication of compatible tables. |
| [AlgorithmMath.Matrix.Order.Median](../AlgorithmMath/Matrix/Order/Median.lean) | `Tournament.sorted_middle`, `Tournament.middle_pair_pair` | Read the upper median from a sorted permutation, including ties. |
| [AlgorithmMath.Matrix.Elimination.Basic](../AlgorithmMath/Matrix/Elimination/Basic.lean) | `Elimination.solution`, `Elimination.Batch.solves` | Total inverse convention. A unit determinant gives a solution for every column. |
| [AlgorithmMath.Matrix.Elimination.GaussJordan](../AlgorithmMath/Matrix/Elimination/GaussJordan.lean) | `Elimination.gaussJordan_eq`, `Elimination.nonsingular_iff` | Ordered-field elimination computes the total inverse and detects invertibility. |
| [AlgorithmMath.Matrix.Elimination.Rank](../AlgorithmMath/Matrix/Elimination/Rank.lean) | `row_gram_iff`, `Dense.gramFlag_eq_one` | The Gram determinant tests row independence over an ordered field. |
| [AlgorithmMath.Matrix.Solver.Convergence](../AlgorithmMath/Matrix/Solver/Convergence.lean) | `richardson`, `Richardson.convergence` | Given a solution and contraction factor ρ, the error is at most ρᵏ times the initial error. [Positive diagonal example](../AlgorithmTests/Matrix/Solver/Convergence.lean). |
| [AlgorithmMath.Matrix.Solver.Normal](../AlgorithmMath/Matrix/Solver/Normal.lean) | `normal_apply` | Action of AᵀDA + μI for a rectangular A. |
| [AlgorithmMath.Matrix.Projected.Basic](../AlgorithmMath/Matrix/Projected/Basic.lean) | `Box.Curvature`, `Box.accuracy` | Feasible start, positive smoothness bound and tolerance. Compare the final objective with every feasible point. |
| [AlgorithmMath.Matrix.Factor.Basic](../AlgorithmMath/Matrix/Factor/Basic.lean) | `SparseFactor.run`, `SparseFactor.Good` | Ordered edits and the factor quality predicate used for error estimates. |
| [AlgorithmMath.Matrix.Freivalds.Basic](../AlgorithmMath/Matrix/Freivalds/Basic.lean) | `Freivalds.complete`, `Freivalds.sound`, `Freivalds.mean_rounds` | Exact acceptance, one-sided error and mean trial count on a uniform bit tape. |
| [AlgorithmMath.Graph.Core.Basic](../AlgorithmMath/Graph/Core/Basic.lean) | `Graph.lap_apply`, `Graph.energy_eq` | Nonnegative edge weights. Loops, parallel edges and isolates are allowed. |
| [AlgorithmMath.Graph.Cut.Basic](../AlgorithmMath/Graph/Cut/Basic.lean) | `Cut.energy_eq_capacity`, `Cut.balance_pos` | Boundary weight from an indicator and the criterion for positive balance. |
| [AlgorithmMath.Graph.Energy.Basic](../AlgorithmMath/Graph/Energy/Basic.lean) | `energy`, `EnergyInput.complete`, `Cut.membership` | The full sum of weighted squared edge differences equals the quadratic form. Use the indicator vector for a cut. |
| [AlgorithmMath.UniformCut.LocalSearch.Minimum](../AlgorithmMath/UniformCut/LocalSearch/Minimum.lean) | `RAM.Improve.correct` | For a valid starting cut, no valid single flip improves the final score. |
| [AlgorithmMath.NonuniformCut.Relaxation.Graph](../AlgorithmMath/NonuniformCut/Relaxation/Graph.lean) | `graph_integrality_gap` | Edge-list version of the nonuniform cut gap, with positive demand as in the theorem. |
| [AlgorithmMath.Discrepancy.Signing.Existence](../AlgorithmMath/Discrepancy/Signing/Existence.lean) | `signing_operatorNorm` | Hermitian family of rank ≤ r, r ≥ 1, starting point in the cube. [Zero start](../AlgorithmTests/Discrepancy/Signing.lean). |

## Vectors and order statistics

Open `MatrixAlgorithms`. Start with the [reduction client](../AlgorithmTests/Matrix/Vector/Reduction.lean).
For a certified scalar expression `e` of price b, `e.sum_call` reads live
vectors at arbitrary bases in ≤ (b+8)n+4 steps. `e.sum_time` adds setup and
output. `e.sum_run` includes halt and `e.sum_work` exports the linear bound.

| Module | Try with `#check` | Operation and cost |
|---|---|---|
| [MatrixKernels.Vector.Reduction](../MatrixKernels/Vector/Reduction.lean) | `Scalar.sum_call`, `Scalar.sum_run`, `Scalar.sum_work`, `Vector.product`, `Vector.differenceSquared`, `Vector.weightedSquare` | Sum a binary expression in (b+8)n+11. Dot product 9n+11. Squared distance or weighted squares 10n+11. |
| [MatrixKernels.Vector.Arithmetic](../MatrixKernels/Vector/Arithmetic.lean) | `Vector.add_work`, `Vector.diagonal_work`, `Vector.scale_work` | Overwrite the first vector. Addition and diagonal multiplication 10n+9, scalar multiplication 8n+9. [Empty inputs](../AlgorithmTests/Matrix/Vector/Arithmetic.lean). |
| [MatrixKernels.Vector.LowerBound](../MatrixKernels/Vector/LowerBound.lean) | `Vector.dot_not_free`, `Vector.add_not_free` | No block can realize either operation for all encoded pairs in zero steps, even before halt. |
| [MatrixKernels.Vector.Composition](../MatrixKernels/Vector/Composition.lean) | `Vector.add_exact`, `Vector.twice_work`, `Vector.square_work`, `Vector.squared_work` | Addition exactly 10n+9. Compute x+2y in 20n+12, ‖x‖² in 7n+9, ‖x+y‖² in 17n+14. [Examples](../AlgorithmTests/Matrix/Vector/Arithmetic.lean). |
| [MatrixKernels.Vector.Pointwise](../MatrixKernels/Vector/Pointwise.lean) | `Vector.zip_step`, `Vector.zip_work`, `Vector.div_work` | Paired update (b+9)n+9. Subtraction costs one scalar instruction, min/max two, total division four. [Zero divisor](../AlgorithmTests/Matrix/Vector/Pointwise.lean). |
| [MatrixKernels.Vector.Reciprocal](../MatrixKernels/Vector/Reciprocal.lean) | `Vector.reciprocal_work` | Total reciprocals in place, 12n+7. Zero maps to zero. |
| [MatrixKernels.Vector.Normalize](../MatrixKernels/Vector/Normalize.lean) | `Vector.normalize_spec` | Divide by the sum with total division. Live block 14n+15. |
| [MatrixKernels.Vector.StoredPair](../MatrixKernels/Vector/StoredPair.lean) | `Pipeline.mapSum`, `Pipeline.time`, `Pipeline.fusion`, `Pipeline.reload_time` | Map then reduce with prices b,c in (b+c+17)n+14. Fusion saves 9n+3 in the budget. [Worked proof](../AlgorithmTests/Matrix/Tutorial.lean). |
| [MatrixKernels.Vector.Total](../MatrixKernels/Vector/Total.lean) | `Vector.total_work` | Sum a list, 6n+9. |
| [MatrixKernels.Vector.Fold](../MatrixKernels/Vector/Fold.lean) | `Vector.fold_work` | Left fold from zero, (b+5)n+9 for a certified binary block fitting the label bound. |
| [MatrixKernels.Vector.Extrema](../MatrixKernels/Vector/Extrema.lean) | `Extrema.minimum_work`, `Extrema.maximum_work` | Nonempty input, 7n+2. |
| [MatrixKernels.Indexed.GatherScatter](../MatrixKernels/Indexed/GatherScatter.lean) | `Indexed.gather_work`, `Indexed.scatter_work` | m valid indices. Gather in 9m+10, add into an existing vector in 11m+12. [Repeated indices](../AlgorithmTests/Matrix/Vector/Indexed.lean). |
| [MatrixKernels.Indexed.WeightedScatter](../MatrixKernels/Indexed/WeightedScatter.lean) | `Indexed.weighted_work` | Initialize n zeros before adding m contributions, 4n+11m+18. [Repeated keys](../AlgorithmTests/Matrix/Vector/Indexed.lean). |
| [MatrixKernels.Order.Sort](../MatrixKernels/Order/Sort.lean) | `Tournament.correct`, `Tournament.run`, `Tournament.work` | Sorted permutation and inverse, ties allowed. 24+59n+19n⌊log₂ n⌋. |
| [MatrixKernels.Order.MedianWork](../MatrixKernels/Order/MedianWork.lean) | `Tournament.medians`, `Tournament.median_work` | Upper median per row, zero for empty rows. 16+m(sortTime(n)+12). |

## Matrix operations

Open `MatrixAlgorithms`. The [sparse client](../AlgorithmTests/Matrix/Product/Sparse.lean)
and [dense client](../AlgorithmTests/Matrix/Product/Dense.lean) use the same naming
scheme for m rows and n columns. For COO, z counts **stored entries**, including
zeros and repetitions. The [live example](../AlgorithmTests/Matrix/Product/LiveProduct.lean)
extracts the frame and count from the same execution.

| Module | Try with `#check` | Representation and cost |
|---|---|---|
| [MatrixKernels.COO.MulVec](../MatrixKernels/COO/MulVec.lean) | `COO.mulVec_eq`, `COO.mulVec_call`, `COO.mulVec_exact`, `COO.mulVec_time`, `COO.mulVec_run`, `COO.mulVec_work` | Three coordinate arrays and x. Exactly 4m+16z+24 in the block and 4m+16z+25 through halt. O(m+z+1) work, width includes n. |
| [MatrixKernels.Dense.MulVec](../MatrixKernels/Dense/MulVec.lean) | `Dense.mulVec_eq`, `Dense.mulVec_call`, `Dense.mulVec_time`, `Dense.mulVec_run`, `Dense.mulVec_work` | x followed by length-prefixed rows. m(9n+11)+16. |
| [MatrixKernels.COO.Transpose](../MatrixKernels/COO/Transpose.lean) | `COO.transpose_work` | Copy a coordinate table in transposed order, 21z+49. Use `COO.swap` for a mathematical view. |
| [MatrixKernels.RowMajor.Arithmetic](../MatrixKernels/RowMajor/Arithmetic.lean) | `Dense.add_work`, `Dense.scale_work` | Flat tables, in-place sum 10mn+10 or scale 8mn+10. |
| [MatrixKernels.RowMajor.Transpose](../MatrixKernels/RowMajor/Transpose.lean) | `Dense.trans_work` | Transpose to a fresh flat table, 11mn+20. |
| [MatrixKernels.RowMajor.Product](../MatrixKernels/RowMajor/Product.lean) | `Dense.Product.time`, `Dense.Product.mul_work` | Multiply flat m×n and n×k tables in 20mnk+4mk+33. [Empty and rectangular cases](../AlgorithmTests/Matrix/Product/RowMajor.lean). |
| [MatrixKernels.RowMajor.SampleTrace](../MatrixKernels/RowMajor/SampleTrace.lean) | `Dense.SampleTrace.contract`, `Dense.SampleTrace.limit` | Nonempty table, exact uniform choice and unbiased signed trace estimator. |
| [MatrixKernels.RowMajor.Trace](../MatrixKernels/RowMajor/Trace.lean) | `Dense.trace_work` | Diagonal sum on a flat n×n table, 8n+9. |
| [MatrixKernels.Dense.Bilinear](../MatrixKernels/Dense/Bilinear.lean) | `Bilinear.dense_linear` | yᵀAx with length-prefixed rows, 9mn+20m+24. |
| [MatrixKernels.COO.Bilinear](../MatrixKernels/COO/Bilinear.lean) | `Bilinear.sparse_linear` | yᵀAx with COO entries, 13m+16z+33. [Examples](../AlgorithmTests/Matrix/Product/Bilinear.lean). |
## Operator queries

Open `MatrixAlgorithms`. A [client](../AlgorithmTests/Matrix/Operator/Composite.lean) composes
a dense matrix with a sparse one. Given `A : Plan F` and `B : Plan G`,
write `A.comp B` and supply `Chain.of a b`. The inner query B receives x.
A receives the result Bx. Query prices may depend on the actual vector.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [MatrixKernels.Operator.Family](../MatrixKernels/Operator/Family.lean) | `Operator.Family.correct`, `Operator.unit`, `Operator.diagonal`, `Operator.rows`, `Operator.triples` | Stored leaves, m outputs. Block prices 7m+3, 10m+4, m(9n+11)+7 and 4m+16z+15 respectively. |
| [MatrixKernels.Operator.Application](../MatrixKernels/Operator/Application.lean) | `Operator.Application.result`, `Operator.Application.run`, `Operator.Application.work` | One stored leaf with price M, pre-encoded input. Block M+10, through halt M+11 with fitting labels. [Graph queries](../AlgorithmTests/Graph/Edges.lean). |
| [MatrixKernels.Operator.Service](../MatrixKernels/Operator/Service.lean) | `Operator.Implements.query`, `Operator.Implements.query_writes`, `Operator.twoQueries` | Persistent storage. Live block adds 4 per query. To apply a square operator twice with a paid copy, add 7n+14 to the two prices. [Live neighbor](../AlgorithmTests/Matrix/Operator/Service.lean). |
| [MatrixKernels.Operator.Plans](../MatrixKernels/Operator/Plans.lean) | `Operator.Family.plan`, `Operator.Plan.comp`, `Operator.Chain.of`, `Operator.Plan.action_comp`, `Operator.Plan.cost_comp`, `Operator.Plan.query_call`, `Operator.Plan.query_run`, `Operator.Plan.query_work` | Lift a leaf at zero extra query cost. Composition costs the sum of both prices plus 7m+60. Encoded call adds 13, through halt 14. |
| [MatrixKernels.Operator.Plans](../MatrixKernels/Operator/Plans.lean) | `Operator.Plan.add`, `Operator.Plan.scale`, `Operator.Plan.shift`, `Operator.shiftInput`, `Operator.Plan.cost_shift` | Addition, scaling and square shift add 10m+59, 8m+26 and 25m+88 respectively. |
| [MatrixKernels.Operator.Normal](../MatrixKernels/Operator/Normal.lean) | `Operator.weightedNormal`, `Operator.weights`, `Operator.Plan.cost_sandwich` | Share forward and reverse storage. Prove that the reverse acts as transpose for the normal matrix interpretation. Charge both calls, diagonal, copies and shift. |
| [MatrixKernels.Operator.Shared](../MatrixKernels/Operator/Shared.lean) | `Shared.result`, `Shared.once`, `Shared.work` | Compute (‖Ax‖², Ax+y) from one product. Block price M+17m+30 for query price M. [Memory cases](../AlgorithmTests/Matrix/Operator/Shared.lean). |

## Linear systems and optimization

Open `MatrixAlgorithms`. For an unknown iteration count supplied at runtime,
use the [plan solver](../AlgorithmTests/Matrix/Solver/Iteration.lean). The solver
returns the vector after k iterations. The error estimate needs a solution and
a contraction. Positive definiteness plays no role in the execution proof.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [LinearSolvers.Plans.Richardson](../LinearSolvers/Plans/Richardson.lean) | `Solver.diagonalProblem`, `Solver.solve`, `Solver.solve_eq`, `Solver.convergence`, `Solver.solve_call`, `Solver.solve_run`, `Solver.solve_time`, `Solver.solve_work` | x ↦ x + ηB(b−Ax). For query bounds T,U, 23+k(T+U+21n+33). Use `Solver.envelope` for bounds only on the trajectory. |
| [LinearSolvers.Preconditioned.Diagonal](../LinearSolvers/Preconditioned/Diagonal.lean) | `Preconditioned.solve_run`, `Preconditioned.dense_bound`, `Preconditioned.sparse_bound` | Two leaves with explicit buffer reuse. For a diagonal preconditioner, 23+k(9n²+42n+34) dense or 23+k(35n+16z+42) COO. [Examples](../AlgorithmTests/Matrix/Solver/Preconditioned.lean). |
| [LinearSolvers.Dense.Work](../LinearSolvers/Dense/Work.lean) | `Richardson.solve_run`, `Richardson.zero_steps`, `Richardson.solve_approx`, `Richardson.solve_work` | Dedicated dense identity correction, 22+k(9n²+39n+21). The big-O theorem takes a schedule. [Half steps](../AlgorithmTests/Matrix/Solver/Dense.lean). |
| [LinearSolvers.Plans.NormalWork](../LinearSolvers/Plans/NormalWork.lean) | `Normal.action`, `Normal.solve_time`, `Normal.error` | Shifted COO normal system with diagonal preconditioner, 23+k(21m+67n+32z+282). [Repeated entries](../AlgorithmTests/Matrix/Solver/Normal.lean). |
| [LinearSolvers.Factor.Work](../LinearSolvers/Factor/Work.lean) | `Preconditioned.factored_time`, `Preconditioned.factored_bound`, `Preconditioned.energy_run` | Supplied factor with q ordered edits, 23+k(45n+16z+34q+68). Energy estimate needs a symmetric matrix, good positive factor, zero start, unit rate and k=4p. [Example](../AlgorithmTests/Matrix/Solver/Factor.lean). |
| [LinearSolvers.Projected.Work](../LinearSolvers/Projected/Work.lean) | `Projected.Problem.accurate`, `Projected.Problem.work`, `Projected.sparse` | Box-constrained quadratic, L, ε positive. Feasible start and curvature give ε accuracy. Includes computing k, 10n+39+k(T+50n+42). [COO proof](../AlgorithmTests/Matrix/Solver/Box.lean). |
| [MatrixKernels.Elimination.Inverse](../MatrixKernels/Elimination/Inverse.lean) | `Elimination.invert`, `Elimination.inverse_time`, `Elimination.inverse_cubic` | Total inverse of a flat square table, 48n³+23n²+23n+36. [Singular case](../AlgorithmTests/Matrix/Elimination/Inverse.lean). |
| [MatrixKernels.Elimination.SolveWork](../MatrixKernels/Elimination/SolveWork.lean) | `Elimination.solution`, `Elimination.solve_cubic` | A⁻¹b, 48n³+37n²+27n+41. |
| [MatrixKernels.Elimination.SolvePair](../MatrixKernels/Elimination/SolvePair.lean) | `Elimination.pair_cubic` | Two right-hand sides, one inverse, 48n³+51n²+31n+60. |
| [MatrixKernels.Elimination.BatchSolve](../MatrixKernels/Elimination/BatchSolve.lean) | `Elimination.Batch.solves`, `Elimination.Batch.prepare`, `Elimination.Batch.run`, `Elimination.Batch.work` | A⁻¹B for k columns, O(1+n³+nk(n+1)). For all three solve routes the equation requires a unit determinant. [Batch cases](../AlgorithmTests/Matrix/Elimination/Batch.lean). |
| [MatrixKernels.Elimination.Gram](../MatrixKernels/Elimination/Gram.lean) | `Dense.gramFlag_eq_one`, `Dense.gram_work` | Row independence of m×n input via AAᵀ, O(1+mn+m²n+m³). [Rank cases](../AlgorithmTests/Matrix/Elimination/Gram.lean). |
| [MatrixKernels.Rational.Matrix](../MatrixKernels/Rational/Matrix.lean) | `Rational.inverse_work`, `Rational.solve_work`, `Rational.pair_work`, `Rational.rank_work` | Corresponding rational programs with the same instruction charges. See [bit complexity](#bit-complexity) for other cost models. |

## Randomized verification

Open `MatrixAlgorithms`. For square n×n matrices the verifier checks A(Bx)=Cx
on blocks of n bits. Let f=27n²+51n+53. A correct product always passes.
For a false product and a uniform tape of at least kn bits, false acceptance
has probability ≤ 2⁻ᵏ. [Use both the error and expectation](../AlgorithmTests/Matrix/Randomized.lean).

| Module | Try with `#check` | Which work is charged |
|---|---|---|
| [MatrixKernels.Freivalds.Work](../MatrixKernels/Freivalds/Work.lean) | `Freivalds.verify_call`, `Freivalds.verify_run`, `Freivalds.verify_work` | Supplied tape, r ≤ k trials actually reached. rn bits read and 20+rf instructions. [Early exit](../AlgorithmTests/Matrix/Freivalds.lean). |
| [MatrixKernels.Freivalds.Law](../MatrixKernels/Freivalds/Law.lean) | `Freivalds.realization`, `Freivalds.expected` | Fair supplied tape. Expected verification budget ≤ 20+2f on false products. |
| [MatrixKernels.Freivalds.Supply](../MatrixKernels/Freivalds/Supply.lean) | `Freivalds.supplied`, `Freivalds.expected_supplied` | WordRAM fills all kn bits before the shared-buffer verifier starts. Add 6kn+7 even on early rejection. [Both machines](../AlgorithmTests/Matrix/FreivaldsSupply.lean). |

## Graph algorithms

Open `GraphAlgorithms`. Here n counts vertices and m stored edges.
The [energy client](../AlgorithmTests/Graph/Energy.lean) uses the same scan
for the quadratic form and for capacity. [Assembled queries](../AlgorithmTests/Graph/Edges.lean)
cover incidence, its transpose, degrees and the Laplacian. For exact responses, refinement
and sampled elimination see the [graph guide](../GraphAlgorithms/README.md).

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [GraphAlgorithms.Energy.Work](../GraphAlgorithms/Energy/Work.lean) | `energy_call`, `energy_run`, `energy_work`, `Cut.capacity_work` | xᵀLx or capacity from membership, 17m+12. A live output pointer costs 17m+13 in the block. |
| [GraphAlgorithms.Cut.Score](../GraphAlgorithms/Cut/Score.lean) | `Cut.score_run`, `Cut.score_work` | Proper cut, also return balance and expansion, 17m+6n+25. [Examples](../AlgorithmTests/Graph/Cut.lean). |
| [GraphAlgorithms.Energy.Flow](../GraphAlgorithms/Energy/Flow.lean) | `flowEnergy_work` | Sum resistance times squared flow from two vectors, 10m+11. [Example](../AlgorithmTests/Graph/FlowEnergy.lean). |
| [GraphAlgorithms.Edges.Incidence](../GraphAlgorithms/Edges/Incidence.lean) | `Edges.incidence_work` | Oriented edge differences Bx, 14m+22. |
| [GraphAlgorithms.Edges.Transpose](../GraphAlgorithms/Edges/Transpose.lean) | `Edges.transpose_work` | Accumulate Bᵀy, 4n+23m+29. |
| [GraphAlgorithms.Edges.Degree](../GraphAlgorithms/Edges/Degree.lean) | `Edges.degree_work` | Weighted degrees, both ends counted, 4n+22m+26. |
| [GraphAlgorithms.Edges.Laplacian](../GraphAlgorithms/Edges/Laplacian.lean) | `Edges.lap_work` | Lx from edges, 4n+38m+29. |
| [GraphAlgorithms.Solver.ShiftedLaplacian](../GraphAlgorithms/Solver/ShiftedLaplacian.lean) | `ShiftedLap.action`, `ShiftedLap.solve_time` | Diagonally preconditioned shifted Laplacian, 23+k(54m+67n+278). |
| [GraphAlgorithms.Solver.Work](../GraphAlgorithms/Solver/Work.lean) | `Solver.refinement`, `Solver.work` | Supported graph and consistent right-hand side. Pay preparation, O(n+1) setup and k times a correction plus O(n+m+1). [Projection solver](../GraphAlgorithms/Solver/Projection.lean). |
| [GraphAlgorithms.Smoothing.Work](../GraphAlgorithms/Smoothing/Work.lean) | `Smoothing.program_run`, `Smoothing.program_error`, `Smoothing.linear` | Graph smoothing from raw graph and signal, 15n+22m+49+k(19n+38m+30). [One step](../AlgorithmTests/Graph/Smoothing.lean). |
| [GraphAlgorithms.Sweep.Work](../GraphAlgorithms/Sweep/Work.lean) | `Sweep.valid`, `Sweep.work`, `Sweep.scored_work` | Optimal threshold cut for a nonconstant signal, O(m+n log n). [Tie handling](../AlgorithmTests/Graph/Sweep.lean). |
| [GraphAlgorithms.Coalesce.Work](../GraphAlgorithms/Coalesce/Work.lean) | `Coalesce.work` | Combine parallel edges in O(n²+m+1). [Example](../AlgorithmTests/Graph/Coalesce.lean). |
| [GraphAlgorithms.Schur.Machine.Work](../GraphAlgorithms/Schur/Machine/Work.lean) | `Schur.Machine.solve_work` | Exact consistent network system under `Network`, including singular systems. O(n³+m+1) with `System.size`. |
| [GraphAlgorithms.Electrical.Probe.Work](../GraphAlgorithms/Electrical/Probe/Work.lean) | `Electrical.Probe.work` | Response table with q probes, O(n³+m+qn²+mq+q+1). |
| [GraphAlgorithms.Electrical.Power.Work](../GraphAlgorithms/Electrical/Power/Work.lean) | `Electrical.Power.execute`, `Electrical.Power.work` | Repeated electrical response with cap r, O(n³+m+r(n²+1)+1). [Example](../AlgorithmTests/Graph/Power.lean). |
| [GraphAlgorithms.Sampled.Certified](../GraphAlgorithms/Sampled/Certified.lean) | `Elim.Incidence.Machine.measured`, `Elim.Incidence.Machine.log_builder` | Positive shifts and supplied finite-law samples. Expected cost from `measured`, failure ≤ 1/k with enough copies and k positive. [Builder example](../AlgorithmTests/Graph/Builder.lean). |
| [GraphAlgorithms.Sampled.Online.Low.Paper](../GraphAlgorithms/Sampled/Online/Low/Paper.lean) | `Elim.Incidence.Machine.Exact.theoremB1`, `Elim.Incidence.Machine.Exact.LowPivot.Result.word_time` | [Low-degree factorization](EXACT_RANDOMNESS.md#appendix-b-and-the-low-degree-builder) with deterministic sparsity and a joint accuracy and deadline guarantee. [Regression proofs](../AlgorithmTests/Graph/Online.lean). |
| [GraphAlgorithms.Sampled.Online.Complexity](../GraphAlgorithms/Sampled/Online/Complexity.lean) | `Elim.Incidence.Machine.Exact.theorem31`, `Elim.Incidence.Machine.Exact.theorem11`, `Elim.Incidence.Machine.Exact.theorem12`, `Elim.Incidence.Machine.Exact.iteration12`, `Elim.Incidence.Machine.Exact.solver_cost` | [Exact adaptive Kyng–Sachdeva](EXACT_RANDOMNESS.md) from fresh words or fair bits, including computed parameters, expected costs and a bounded driver. [Regression proofs](../AlgorithmTests/Graph/Online.lean). |
| [GraphAlgorithms.Sampled.Discrete.Public](../GraphAlgorithms/Sampled/Discrete/Public.lean) | `Elim.Incidence.Machine.Stream.solve_words`, `Elim.Incidence.Machine.Stream.solve_bits`, `Elim.Incidence.Machine.Stream.solve_space` | Kyng–Sachdeva from discrete randomness with joint error, runtime and workspace guarantees. [Examples](../AlgorithmTests/Graph/Discrete.lean). |
| [GraphAlgorithms.Sampled.Radix.Connected](../GraphAlgorithms/Sampled/Radix/Connected.lean) | `Elim.Incidence.Machine.Radix.paper_factor`, `Elim.Incidence.Machine.Radix.paper_solve` | [Kyng–Sachdeva](KYNG_SACHDEVA.md) with supplied radix tickets. Connected graph and zero-sum demand, expected and high-probability O(m log³ n (1+p)) steps for p bits of relative energy accuracy at polynomial confidence. [Examples](../AlgorithmTests/Graph/Laplacian.lean). |

## Sparsest cut

For uniform cut open `UniformCut`. A local optimum and a probabilistic
approximation are different conclusions. See the [uniform guide](../SparsestCut/Uniform/README.md)
and [sparse solver notes](../SPARSE_SOLVER.md) for the representations.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [SparsestCut.Uniform.Score.List](../SparsestCut/Uniform/Score/List.lean) | `RAM.scoreList_work` | Valid listed side on n vertices and m edges. Build membership and score in O(n+m+1). [Example](../AlgorithmTests/UniformCut/Cuts.lean). |
| [SparsestCut.Uniform.LocalSearch.PassWork](../SparsestCut/Uniform/LocalSearch/PassWork.lean) | `RAM.Improve.call`, `RAM.Improve.run` | One in-place pass on a valid cut, 17m+6n+32+n(17m+6n+44). |
| [SparsestCut.Uniform.LocalSearch.Work](../SparsestCut/Uniform/LocalSearch/Work.lean) | `RAM.Improve.correct`, `RAM.Improve.Search.run`, `RAM.Improve.Search.work` | Repeat to local optimality. For r improving passes and P=n(17m+6n+44)+4, pay 17m+6n+31+P+r(P+2). [Client](../AlgorithmTests/UniformCut/LocalSearch.lean). |
| [SparsestCut.Uniform.Reference.Policy](../SparsestCut/Uniform/Reference/Policy.lean) | `RAM.reference` | Connected positive loop-free input, n≥2, m≤n². O(√log n) approximation with failure ≤ n⁻ᶜ. The policy limit ≤ 5n³⁹ counts rounds. |
| [SparsestCut.Uniform.Game.MeasuredWork](../SparsestCut/Uniform/Game/MeasuredWork.lean) | `Game.verified` | Conditional work of the fast reduction under routing, setup and solve hypotheses. The general planner and continuous draws remain outside the RAM costs. |
| [SparsestCut.Uniform.Solver.NearLinearWork](../SparsestCut/Uniform/Solver/NearLinearWork.lean) | `RAM.expected_near`, `RAM.nearWork` | Positive shifts and supplied tickets under the specified law. Expected checked trial ≤ 16,000,000 times `nearWork`. [Examples](../AlgorithmTests/UniformCut/NearLinear.lean). |
| [AlgorithmMath.UniformCut.Complexity.Capped](../AlgorithmMath/UniformCut/Complexity/Capped.lean) | `Work.capped` | Transfer to a causal approximate randomized solver under its numerical, success and time hypotheses. A tail bound alone does not implement a timeout. |

For nonuniform cut open `SC`. Here m counts
trials. See [the reduction guide](../SparsestCut/Nonuniform/README.md) for the
input-height measure U, demand conditions and precision.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [AlgorithmMath.NonuniformCut.Reduction.EndToEnd](../AlgorithmMath/NonuniformCut/Reduction/EndToEnd.lean) | `freeCut`, `fromBits`, `run`, `rounding_reduction` | Check components before rounding. Without a free cut, need a certified rational SDP point and fair bits for the guarantee. [Path trial](../AlgorithmTests/NonuniformCut/Rounding.lean). |
| [SparsestCut.Nonuniform.Components.Work](../SparsestCut/Nonuniform/Components/Work.lean) | `Scores.Component.work` | Find a free cut from weight matrices, O(n⁴+1). [Disconnected input](../AlgorithmTests/NonuniformCut/Components.lean). |
| [SparsestCut.Nonuniform.Score.Work](../SparsestCut/Nonuniform/Score/Work.lean) | `Scores.work` | Select the best eligible threshold from m score rows in 21+12n+m(17+21n+18n³). [Ties](../AlgorithmTests/NonuniformCut/Score.lean). |
| [SparsestCut.Nonuniform.Batch.Work](../SparsestCut/Nonuniform/Batch/Work.lean) | `BatchRAM.work` | Raw rational Gram data, entry bound, weights and tape. For symmetric PSD input at the stated height, ≤ 2000(U+1)⁶. [Batch example](../AlgorithmTests/NonuniformCut/Batch.lean). |
| [SparsestCut.Nonuniform.Supply.Reduction](../SparsestCut/Nonuniform/Supply/Reduction.lean) | `Tapes.reduction` | Conditional reduction with confidence t and failure ≤ 2⁻ᵗ. Add 6k+7 for k fair bits. Excludes SDP optimization and transfer between machines. |

## Matrix discrepancy

Open `MatrixDiscrepancy`. The [signing theorem](../AlgorithmMath/Discrepancy/Signing/Existence.lean)
is independent of the implementation. The [arithmetic guide](../Discrepancy/README.md#what-is-timed)
lists the operands of each timed call.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Discrepancy.Algorithm.RoundWork](../Discrepancy/Algorithm/RoundWork.lean) | `Algorithm.Input.round_correct`, `Algorithm.Input.round_calls`, `Algorithm.Input.polynomial` | Gaussian-rational rounding. The stated search and update budget is polynomial in the algorithm limit. Trajectory data, potential evaluation and sign reconstruction are separate obligations. |
| [Discrepancy.Algorithm.TrialTest](../Discrepancy/Algorithm/TrialTest.lean) | `Algorithm.TrialTest.run`, `Algorithm.TrialTest.work` | Compare three supplied ordered-field operands in ≤ 12 steps. [Equality and rejection](../AlgorithmTests/Discrepancy/TrialTest.lean). |
| [Discrepancy.Gaussian.Determinant.Work](../Discrepancy/Gaussian/Determinant/Work.lean) | `Gaussian.Exact.RAM.determinant_work` | Exact Gaussian-rational determinant, 16n³+35n+17. [Checks](../AlgorithmTests/Discrepancy/Determinant.lean). |
| [Discrepancy.Gaussian.Inverse.Work](../Discrepancy/Gaussian/Inverse/Work.lean) | `Gaussian.Exact.RAM.Double.inverse_work` | Total inverse via doubled real dimension, 384n³+204n²+46n+46. |
| [Discrepancy.Gaussian.Interpolation.Work](../Discrepancy/Gaussian/Interpolation/Work.lean) | `Gaussian.Exact.RAM.Interpolation.coefficients_work` | Characteristic polynomial from raw entries in O(n⁴+1). |
| [Discrepancy.Gaussian.Taylor.Work](../Discrepancy/Gaussian/Taylor/Work.lean) | `Gaussian.Exact.RAM.Translate.decides`, `Gaussian.Exact.RAM.Translate.psd_work` | PSD decision on Hermitian input using the polynomial and quadratic translation. [Checks](../AlgorithmTests/Discrepancy/Taylor.lean). |
| [Discrepancy.Gaussian.Dyadic.Work](../Discrepancy/Gaussian/Dyadic/Work.lean) | `Gaussian.Exact.RAM.Dyadic.execute`, `Gaussian.Exact.RAM.Dyadic.approximates` | Dyadic search, O(1+n⁴+H(n²+1)+H²) at height H. Approximation requires nonzero PSD input. |

## Bit complexity

Open `BitComplexity`. The [comparison](../BitComplexity/README.md#comparing-the-two-tape-algorithms)
explains the two input formats. The bit budget for one encoding does not
include conversion from the other.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [AlgorithmMath.Bits.Arithmetic.IntegerDot](../AlgorithmMath/Bits/Arithmetic/IntegerDot.lean) | `IntegerDot.Small`, `IntegerDot.partialSum`, `IntegerDot.fits` | Magnitudes < 2ᵇ. Signed partial sums fit 2b+⌈log₂(n+1)⌉+2 bits. |
| [AlgorithmMath.Bits.Arithmetic.Fraction](../AlgorithmMath/Bits/Arithmetic/Fraction.lean) | `Fraction.Fits.div_bound`, `Fraction.growth_bits` | Unreduced division uses b+c bits for b- and c-bit operands. [Total division](../AlgorithmTests/Bits/Fractions.lean). |
| [BitComplexity.Streaming.TapeDot](../BitComplexity/Streaming/TapeDot.lean) | `Bit.tapeDot` | Signed stream and six blank work tapes, ≤ 146(n+1)(b+⌈log₂(n+2)⌉)² ticks. |
| [BitComplexity.Wire.RAM.SizeBound](../BitComplexity/Wire/RAM/SizeBound.lean) | `Wire.RAM.transfer`, `Wire.RAM.table_time` | Simulate a successful rational execution. The structural bound includes store lengths, wire sizes and execution length. [Wire examples](../AlgorithmTests/Bits/Wire.lean). |
| [BitComplexity.Dot.Time](../BitComplexity/Dot/Time.lean) | `Wire.RAM.compiledDot`, `Wire.RAM.twoMachines` | Raw encoded vectors, time `dotTime n b` including lookup and halt. |

## Machine proofs

Open `RAMLib`. Follow [negation](../RAMLib/Algebraic/Negation.lean) for a
first proof and the [RAM guide](../RAMLib/README.md) for scratch, width,
sampler and register conventions.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [RAMLib.Algebraic.Negation](../RAMLib/Algebraic/Negation.lean) | `Algebraic.Negation.program_spec`, `Algebraic.Negation.opposite_work` | Load, negate, store and halt. Four instructions. |
| [RAMLib.Algebraic.Routine](../RAMLib/Algebraic/Routine.lean) | `Routine.andThen`, `Routine.via`, `Routine.run`, `Routine.work` | For compatible representations, add costs on successive values. Charge adapters separately. One final halt. |
| [RAMLib.GenericRAM.Loop](../RAMLib/GenericRAM/Loop.lean) | `Realizes.loop`, `Realizes.foldRange` | Supply invariant and step contract. Charge actual step prices, tests and back jumps. |
| [RAMLib.GenericRAM.Recursion](../RAMLib/GenericRAM/Recursion.lean) | `Realizes.tailRec` | Strict rank decrease, block budget sums step+2 then adds 2 for exit. |
| [RAMLib.IntegerSearch.Rounded](../RAMLib/IntegerSearch/Rounded.lean) | `Algebraic.IntegerSearch.ceil_spec`, `Algebraic.IntegerSearch.sqrt_spec` | Natural ceiling or integer square root of a natural input. Exact block costs `ceilCost` and `sqrtCost` logarithmic in the result plus two. |
| [RAMLib.Denominator.Work](../RAMLib/Denominator/Work.lean) | `Algebraic.Denominator.work` | Reduced denominator from one rational cell. O((b+1)²) for b=⌈log₂ max(⌈abs(x)⌉,den(x))⌉. |
| [RAMLib.Randomized.Expectation](../RAMLib/Randomized/Expectation.lean) | `Online.Contract`, `Online.expected`, `Online.AverageTime.expected` | [Clocked execution and limiting costs](EXACT_RANDOMNESS.md#clocked-execution) with independent random requests. |
| [RAMLib.Randomized.Weighted.Cost](../RAMLib/Randomized/Weighted/Cost.lean) | `Online.Weighted.contract`, `Online.Weighted.probability` | Exact weighted choice from a cumulative array, with variable consumption and a finite deadline bound. |
| [RAMLib.Sampling.SharedTape](../RAMLib/Sampling/SharedTape.lean) | `Tape.supply`, `Tape.delivered` | Starting with zero register and length k at address zero, produce k shared fair bits in 6k+7. |
| [RAMLib.Sampling.Words.Client](../RAMLib/Sampling/Words/Client.lean) | `Words.Client.verify`, `Words.Client.event` | [Randomized RAM guide](DISCRETE_RANDOMNESS.md). Packed source, clocked program, joint failure, mean time and query count. |
| [RAMLib.Sampling.Prefix](../RAMLib/Sampling/Prefix.lean) | `Adaptive.law`, `Random.Partition.draw_exact`, `Random.Partition.expected_queries` | Adaptive sampling with an actual query counter. |
| [RAMLib.Sampling.Weighted.Law](../RAMLib/Sampling/Weighted/Law.lean) | `Weighted.runs`, `Weighted.exhaustion`, `Weighted.exact_law` | Weighted sampling from generated words with explicit exhaustion. |
| [RAMLib.GenericRAM.Peak](../RAMLib/GenericRAM/Peak.lean) | `Clock.loop`, `Clock.Local.finish` | Peak storage in assembled programs, including temporary writes. |
| [RAMLib.Sampling.Law](../RAMLib/Sampling/Law.lean) | `Sampler.realization`, `Sampler.failure_bound`, `Sampler.expected_time` | Positive range and enough uniform bits for k attempts. Failure ≤ 2⁻ᵏ. Expected consumer budget ≤ 36+18·width(n). [Examples](../AlgorithmTests/Foundations/Sampling.lean). |

# Topic index

[Pure results](#mathematics) · [Vectors](#vectors-and-order-statistics) · [Matrices](#matrix-operations) · [Operators](#operator-queries) · [Solvers](#linear-systems-and-optimization) · [Randomness](#randomized-verification) · [Graphs](#graph-algorithms) · [Laplacian](#laplacian-solver-results) · [Cut](#sparsest-cut) · [Signing](#matrix-discrepancy) · [Bits](#bit-complexity) · [RAM](#machine-proofs)

Copy the **full import** in the first column. Use the namespace given
above each table, or look up the [mathematics namespaces](THEORY.md#source-map).
The declaration names are stable across the library split. Try the sparse product in a file of its own.

```lean
import Algorithms.Matrix.Sparse.MulVec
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

Use `Algorithms.Theory` or a subject import to work across topics without the machine models. The
[audit](../Audit.lean) checks this property for the full import closure.
Choose an individual module below for a smaller dependency tree.

| Import | Try with `#check` | Scope |
|---|---|---|
| [Algorithms.Foundations](../Algorithms/Foundations.lean) | `TailRec.amortized`, `Tape.mean_le_two` | Termination, amortization and finite tape laws |
| [Algorithms.Matrix.Theory](../Algorithms/Matrix/Theory.lean) | `COO.mul_apply`, `Freivalds.sound` | Products, elimination and verification |
| [Algorithms.Solvers.Theory](../Algorithms/Solvers/Theory.lean) | `Richardson.convergence` | Iteration |
| [Algorithms.Graph.Theory](../Algorithms/Graph/Theory.lean) | `Graph.energy_eq`, `Cut.energy_eq_capacity` | Graphs and electrical responses |
| [Algorithms.Matrix.DotProduct.Theory](../Algorithms/Matrix/DotProduct/Theory.lean) | `IntegerDot.fits` | Signed arithmetic |
| [Algorithms.Discrepancy.Theory](../Algorithms/Discrepancy/Theory.lean) | `signing_operatorNorm`, `Algorithm.Input.round_correct` | Signing, directions and search counts |
| [Algorithms.Cut.Uniform.Theory](../Algorithms/Cut/Uniform/Theory.lean) | `RAM.Improve.correct`, `Work.measured` | Local search and conditional work estimates |
| [Algorithms.Cut.Nonuniform.Theory](../Algorithms/Cut/Nonuniform/Theory.lean) | `graph_integrality_gap`, `rounding_reduction` | Relaxation, embedding and conditional rounding |

### Focused mathematics

Use the full import printed in the first column.

| Import | Try with `#check` | Statement and hypotheses |
|---|---|---|
| [Algorithms.Matrix.Vector.Theory](../Algorithms/Matrix/Vector/Theory.lean) | `Vector.inner`, `Vector.squaredDistance_eq`, `Vector.weightedSquares` | Finite sums on two real vectors of common length, including zero. |
| [Algorithms.Matrix.Dense.Theory](../Algorithms/Matrix/Dense/Theory.lean) | `Dense.mulVec_eq` | Rectangular product as a list of row dot products. |
| [Algorithms.Matrix.Sparse.MulVec.Theory](../Algorithms/Matrix/Sparse/MulVec/Theory.lean) | `COO.mul_apply`, `COO.matrix_swap` | Sum stored contributions, or transpose by swapping row and column indices. |
| [Algorithms.Matrix.RowMajor.Theory](../Algorithms/Matrix/RowMajor/Theory.lean) | `Dense.flat_apply`, `Dense.mul` | Row-major indexing and multiplication of compatible tables. |
| [Algorithms.Matrix.Order.Theory.Median](../Algorithms/Matrix/Order/Theory/Median.lean) | `Tournament.sorted_middle`, `Tournament.middle_pair_pair` | Read the upper median from a sorted permutation, including ties. |
| [Algorithms.Matrix.Elimination.Theory](../Algorithms/Matrix/Elimination/Theory.lean) | `Elimination.solution`, `Elimination.Batch.solves` | Total inverse convention. A unit determinant gives a solution for every column. |
| [Algorithms.Matrix.Elimination.Theory.GaussJordan](../Algorithms/Matrix/Elimination/Theory/GaussJordan.lean) | `Elimination.gaussJordan_eq`, `Elimination.nonsingular_iff` | Ordered-field elimination computes the total inverse and detects invertibility. |
| [Algorithms.Matrix.Elimination.Theory.Rank](../Algorithms/Matrix/Elimination/Theory/Rank.lean) | `row_gram_iff`, `Dense.gramFlag_eq_one` | The Gram determinant tests row independence over an ordered field. |
| [Algorithms.Solvers.Richardson.Theory](../Algorithms/Solvers/Richardson/Theory.lean) | `richardson`, `Richardson.convergence` | Given a solution and contraction factor ρ, the error is at most ρᵏ times the initial error. [Positive diagonal example](../Tests/Solvers/Convergence.lean). |
| [Algorithms.Matrix.Operator.Theory.Normal](../Algorithms/Matrix/Operator/Theory/Normal.lean) | `normal_apply` | Action of AᵀDA + μI for a rectangular A. |
| [Algorithms.Solvers.ProjectedGradient.Theory](../Algorithms/Solvers/ProjectedGradient/Theory.lean) | `Box.Curvature`, `Box.accuracy` | Feasible start, positive smoothness bound and tolerance. Compare the final objective with every feasible point. |
| [Algorithms.Solvers.Factorization.Theory](../Algorithms/Solvers/Factorization/Theory.lean) | `SparseFactor.run`, `SparseFactor.Good` | Ordered edits and the factor quality predicate used for error estimates. |
| [Algorithms.Matrix.Freivalds.Theory](../Algorithms/Matrix/Freivalds/Theory.lean) | `Freivalds.complete`, `Freivalds.sound`, `Freivalds.mean_rounds` | Exact acceptance, one-sided error and mean trial count on a uniform bit tape. |
| [Algorithms.Graph.Basic.Theory](../Algorithms/Graph/Basic/Theory.lean) | `Graph.lap_apply`, `Graph.energy_eq` | Nonnegative edge weights. Loops, parallel edges and isolates are allowed. |
| [Algorithms.Graph.Cut.Theory](../Algorithms/Graph/Cut/Theory.lean) | `Cut.energy_eq_capacity`, `Cut.balance_pos` | Boundary weight from an indicator and the criterion for positive balance. |
| [Algorithms.Graph.Energy.Theory](../Algorithms/Graph/Energy/Theory.lean) | `energy`, `EnergyInput.complete`, `Cut.membership` | The full sum of weighted squared edge differences equals the quadratic form. Use the indicator vector for a cut. |
| [Algorithms.Cut.Uniform.LocalSearch.Theory.Minimum](../Algorithms/Cut/Uniform/LocalSearch/Theory/Minimum.lean) | `RAM.Improve.correct` | For a valid starting cut, no valid single flip improves the final score. |
| [Algorithms.Cut.Nonuniform.Relaxation.Theory.Graph](../Algorithms/Cut/Nonuniform/Relaxation/Theory/Graph.lean) | `graph_integrality_gap` | Edge-list version of the nonuniform cut gap, with positive demand as in the theorem. |
| [Algorithms.Discrepancy.Signing.Theory.Existence](../Algorithms/Discrepancy/Signing/Theory/Existence.lean) | `signing_operatorNorm` | Hermitian family of rank ≤ r, r ≥ 1, starting point in the cube. [Zero start](../Tests/Discrepancy/Signing.lean). |

## Vectors and order statistics

Open `MatrixAlgorithms`. Start with the [reduction client](../Tests/Matrix/Vector/Reduction.lean).
For a certified scalar expression `e` of price b, `e.sum_call` reads live
vectors at arbitrary bases in ≤ (b+8)n+4 steps. `e.sum_time` adds setup and
output. `e.sum_run` includes halt and `e.sum_work` exports the linear bound.

| Module | Try with `#check` | Operation and cost |
|---|---|---|
| [Algorithms.Matrix.Vector.Reduction](../Algorithms/Matrix/Vector/Reduction.lean) | `Scalar.sum_call`, `Scalar.sum_run`, `Scalar.sum_work`, `Vector.product`, `Vector.differenceSquared`, `Vector.weightedSquare` | Sum a binary expression in (b+8)n+11. Dot product 9n+11. Squared distance or weighted squares 10n+11. |
| [Algorithms.Matrix.Vector.Arithmetic](../Algorithms/Matrix/Vector/Arithmetic.lean) | `Vector.add_work`, `Vector.diagonal_work`, `Vector.scale_work` | Overwrite the first vector. Addition and diagonal multiplication 10n+9, scalar multiplication 8n+9. [Empty inputs](../Tests/Matrix/Vector/Arithmetic.lean). |
| [Algorithms.Matrix.Vector.LowerBound](../Algorithms/Matrix/Vector/LowerBound.lean) | `Vector.dot_not_free`, `Vector.add_not_free` | No block can realize either operation for all encoded pairs in zero steps, even before halt. |
| [Algorithms.Matrix.Vector.Composition](../Algorithms/Matrix/Vector/Composition.lean) | `Vector.add_exact`, `Vector.twice_work`, `Vector.square_work`, `Vector.squared_work` | Addition exactly 10n+9. Compute x+2y in 20n+12, ‖x‖² in 7n+9, ‖x+y‖² in 17n+14. [Examples](../Tests/Matrix/Vector/Arithmetic.lean). |
| [Algorithms.Matrix.Vector.Pointwise](../Algorithms/Matrix/Vector/Pointwise.lean) | `Vector.zip_step`, `Vector.zip_work`, `Vector.div_work` | Paired update (b+9)n+9. Subtraction costs one scalar instruction, min/max two, total division four. [Zero divisor](../Tests/Matrix/Vector/Pointwise.lean). |
| [Algorithms.Matrix.Vector.Reciprocal](../Algorithms/Matrix/Vector/Reciprocal.lean) | `Vector.reciprocal_work` | Total reciprocals in place, 12n+7. Zero maps to zero. |
| [Algorithms.Matrix.Vector.Normalize](../Algorithms/Matrix/Vector/Normalize.lean) | `Vector.normalize_spec` | Divide by the sum with total division. Live block 14n+15. |
| [Algorithms.Matrix.Vector.StoredPair](../Algorithms/Matrix/Vector/StoredPair.lean) | `Pipeline.mapSum`, `Pipeline.time`, `Pipeline.fusion`, `Pipeline.reload_time` | Map then reduce with prices b,c in (b+c+17)n+14. Fusion saves 9n+3 in the budget. [Worked proof](../Tests/Matrix/Tutorial.lean). |
| [Algorithms.Matrix.Vector.Total](../Algorithms/Matrix/Vector/Total.lean) | `Vector.total_work` | Sum a list, 6n+9. |
| [Algorithms.Matrix.Vector.Fold](../Algorithms/Matrix/Vector/Fold.lean) | `Vector.fold_work` | Left fold from zero, (b+5)n+9 for a certified binary block fitting the label bound. |
| [Algorithms.Matrix.Vector.Extrema](../Algorithms/Matrix/Vector/Extrema.lean) | `Extrema.minimum_work`, `Extrema.maximum_work` | Nonempty input, 7n+2. |
| [Algorithms.Matrix.Indexed.GatherScatter](../Algorithms/Matrix/Indexed/GatherScatter.lean) | `Indexed.gather_work`, `Indexed.scatter_work` | m valid indices. Gather in 9m+10, add into an existing vector in 11m+12. [Repeated indices](../Tests/Matrix/Vector/Indexed.lean). |
| [Algorithms.Matrix.Indexed.WeightedScatter](../Algorithms/Matrix/Indexed/WeightedScatter.lean) | `Indexed.weighted_work` | Initialize n zeros before adding m contributions, 4n+11m+18. [Repeated keys](../Tests/Matrix/Vector/Indexed.lean). |
| [Algorithms.Matrix.Order.Sort](../Algorithms/Matrix/Order/Sort.lean) | `Tournament.correct`, `Tournament.run`, `Tournament.work` | Sorted permutation and inverse, ties allowed. 24+59n+19n⌊log₂ n⌋. |
| [Algorithms.Matrix.Order.MedianWork](../Algorithms/Matrix/Order/MedianWork.lean) | `Tournament.medians`, `Tournament.median_work` | Upper median per row, zero for empty rows. 16+m(sortTime(n)+12). |

## Matrix operations

Open `MatrixAlgorithms`. The [sparse client](../Tests/Matrix/Product/Sparse.lean)
and [dense client](../Tests/Matrix/Product/Dense.lean) use the same naming
scheme for m rows and n columns. For COO, z counts **stored entries**, including
zeros and repetitions. The [live example](../Tests/Matrix/Product/LiveProduct.lean)
extracts the frame and count from the same execution.

| Module | Try with `#check` | Representation and cost |
|---|---|---|
| [Algorithms.Matrix.Sparse.MulVec](../Algorithms/Matrix/Sparse/MulVec.lean) | `COO.mulVec_eq`, `COO.mulVec_call`, `COO.mulVec_exact`, `COO.mulVec_time`, `COO.mulVec_run`, `COO.mulVec_work` | Three coordinate arrays and x. Exactly 4m+16z+24 in the block and 4m+16z+25 through halt. O(m+z+1) work, width includes n. |
| [Algorithms.Matrix.Dense.MulVec](../Algorithms/Matrix/Dense/MulVec.lean) | `Dense.mulVec_eq`, `Dense.mulVec_call`, `Dense.mulVec_time`, `Dense.mulVec_run`, `Dense.mulVec_work` | x followed by length-prefixed rows. m(9n+11)+16. |
| [Algorithms.Matrix.Sparse.Transpose](../Algorithms/Matrix/Sparse/Transpose.lean) | `COO.transpose_work` | Copy a coordinate table in transposed order, 21z+49. Use `COO.swap` for a mathematical view. |
| [Algorithms.Matrix.RowMajor.Arithmetic](../Algorithms/Matrix/RowMajor/Arithmetic.lean) | `Dense.add_work`, `Dense.scale_work` | Flat tables, in-place sum 10mn+10 or scale 8mn+10. |
| [Algorithms.Matrix.RowMajor.Transpose](../Algorithms/Matrix/RowMajor/Transpose.lean) | `Dense.trans_work` | Transpose to a fresh flat table, 11mn+20. |
| [Algorithms.Matrix.RowMajor.Product](../Algorithms/Matrix/RowMajor/Product.lean) | `Dense.Product.time`, `Dense.Product.mul_work` | Multiply flat m×n and n×k tables in 20mnk+4mk+33. [Empty and rectangular cases](../Tests/Matrix/Product/RowMajor.lean). |
| [Algorithms.Matrix.RowMajor.SampleTrace](../Algorithms/Matrix/RowMajor/SampleTrace.lean) | `Dense.SampleTrace.contract`, `Dense.SampleTrace.limit` | Nonempty table, exact uniform choice and unbiased signed trace estimator. |
| [Algorithms.Matrix.RowMajor.Trace](../Algorithms/Matrix/RowMajor/Trace.lean) | `Dense.trace_work` | Diagonal sum on a flat n×n table, 8n+9. |
| [Algorithms.Matrix.Dense.Bilinear](../Algorithms/Matrix/Dense/Bilinear.lean) | `Bilinear.dense_linear` | yᵀAx with length-prefixed rows, 9mn+20m+24. |
| [Algorithms.Matrix.Sparse.Bilinear](../Algorithms/Matrix/Sparse/Bilinear.lean) | `Bilinear.sparse_linear` | yᵀAx with COO entries, 13m+16z+33. [Examples](../Tests/Matrix/Product/Bilinear.lean). |
## Operator queries

Open `MatrixAlgorithms`. A [client](../Tests/Matrix/Operator/Composite.lean) composes
a dense matrix with a sparse one. Given `A : Plan F` and `B : Plan G`,
write `A.comp B` and supply `Chain.of a b`. The inner query B receives x.
A receives the result Bx. Query prices may depend on the actual vector.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Algorithms.Matrix.Operator.Family](../Algorithms/Matrix/Operator/Family.lean) | `Operator.Family.correct`, `Operator.unit`, `Operator.diagonal`, `Operator.rows`, `Operator.triples` | Stored leaves, m outputs. Block prices 7m+3, 10m+4, m(9n+11)+7 and 4m+16z+15 respectively. |
| [Algorithms.Matrix.Operator.Application](../Algorithms/Matrix/Operator/Application.lean) | `Operator.Application.result`, `Operator.Application.run`, `Operator.Application.work` | One stored leaf with price M, pre-encoded input. Block M+10, through halt M+11 with fitting labels. [Graph queries](../Tests/Graph/Edges.lean). |
| [Algorithms.Matrix.Operator.Service](../Algorithms/Matrix/Operator/Service.lean) | `Operator.Implements.query`, `Operator.Implements.query_writes`, `Operator.twoQueries` | Persistent storage. Live block adds 4 per query. To apply a square operator twice with a paid copy, add 7n+14 to the two prices. [Live neighbor](../Tests/Matrix/Operator/Service.lean). |
| [Algorithms.Matrix.Operator.Plans](../Algorithms/Matrix/Operator/Plans.lean) | `Operator.Family.plan`, `Operator.Plan.comp`, `Operator.Chain.of`, `Operator.Plan.action_comp`, `Operator.Plan.cost_comp`, `Operator.Plan.query_call`, `Operator.Plan.query_run`, `Operator.Plan.query_work` | Lift a leaf at zero extra query cost. Composition costs the sum of both prices plus 7m+60. Encoded call adds 13, through halt 14. |
| [Algorithms.Matrix.Operator.Plans](../Algorithms/Matrix/Operator/Plans.lean) | `Operator.Plan.add`, `Operator.Plan.scale`, `Operator.Plan.shift`, `Operator.shiftInput`, `Operator.Plan.cost_shift` | Addition, scaling and square shift add 10m+59, 8m+26 and 25m+88 respectively. |
| [Algorithms.Matrix.Operator.Normal](../Algorithms/Matrix/Operator/Normal.lean) | `Operator.weightedNormal`, `Operator.weights`, `Operator.Plan.cost_sandwich` | Share forward and reverse storage. Prove that the reverse acts as transpose for the normal matrix interpretation. Charge both calls, diagonal, copies and shift. |
| [Algorithms.Matrix.Operator.Shared](../Algorithms/Matrix/Operator/Shared.lean) | `Shared.result`, `Shared.once`, `Shared.work` | Compute (‖Ax‖², Ax+y) from one product. Block price M+17m+30 for query price M. [Memory cases](../Tests/Matrix/Operator/Shared.lean). |

## Linear systems and optimization

Open `MatrixAlgorithms`. For an unknown iteration count supplied at runtime,
use the [plan solver](../Tests/Solvers/Iteration.lean). The solver
returns the vector after k iterations. The error estimate needs a solution and
a contraction. Positive definiteness plays no role in the execution proof.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Algorithms.Solvers.Richardson.Program](../Algorithms/Solvers/Richardson/Program.lean) | `Solver.diagonalProblem`, `Solver.solve`, `Solver.solve_eq`, `Solver.convergence`, `Solver.solve_call`, `Solver.solve_run`, `Solver.solve_time`, `Solver.solve_work` | x ↦ x + ηB(b−Ax). For query bounds T,U, 23+k(T+U+21n+33). Use `Solver.envelope` for bounds only on the trajectory. |
| [Algorithms.Solvers.Preconditioning.Diagonal](../Algorithms/Solvers/Preconditioning/Diagonal.lean) | `Preconditioned.solve_run`, `Preconditioned.dense_bound`, `Preconditioned.sparse_bound` | Two leaves with explicit buffer reuse. For a diagonal preconditioner, 23+k(9n²+42n+34) dense or 23+k(35n+16z+42) COO. [Examples](../Tests/Solvers/Preconditioned.lean). |
| [Algorithms.Solvers.Richardson.Dense.Work](../Algorithms/Solvers/Richardson/Dense/Work.lean) | `Richardson.solve_run`, `Richardson.zero_steps`, `Richardson.solve_approx`, `Richardson.solve_work` | Dedicated dense identity correction, 22+k(9n²+39n+21). The big-O theorem takes a schedule. [Half steps](../Tests/Solvers/Dense.lean). |
| [Algorithms.Solvers.Richardson.NormalWork](../Algorithms/Solvers/Richardson/NormalWork.lean) | `Normal.action`, `Normal.solve_time`, `Normal.error` | Shifted COO normal system with diagonal preconditioner, 23+k(21m+67n+32z+282). [Repeated entries](../Tests/Solvers/Normal.lean). |
| [Algorithms.Solvers.Factorization.Work](../Algorithms/Solvers/Factorization/Work.lean) | `Preconditioned.factored_time`, `Preconditioned.factored_bound`, `Preconditioned.energy_run` | Supplied factor with q ordered edits, 23+k(45n+16z+34q+68). Energy estimate needs a symmetric matrix, good positive factor, zero start, unit rate and k=4p. [Example](../Tests/Solvers/Factor.lean). |
| [Algorithms.Solvers.ProjectedGradient.Work](../Algorithms/Solvers/ProjectedGradient/Work.lean) | `Projected.Problem.accurate`, `Projected.Problem.work`, `Projected.sparse` | Box-constrained quadratic, L, ε positive. Feasible start and curvature give ε accuracy. Includes computing k, 10n+39+k(T+50n+42). [COO proof](../Tests/Solvers/Box.lean). |
| [Algorithms.Matrix.Elimination.Inverse](../Algorithms/Matrix/Elimination/Inverse.lean) | `Elimination.invert`, `Elimination.inverse_time`, `Elimination.inverse_cubic` | Total inverse of a flat square table, 48n³+23n²+23n+36. [Singular case](../Tests/Matrix/Elimination/Inverse.lean). |
| [Algorithms.Matrix.Elimination.SolveWork](../Algorithms/Matrix/Elimination/SolveWork.lean) | `Elimination.solution`, `Elimination.solve_cubic` | A⁻¹b, 48n³+37n²+27n+41. |
| [Algorithms.Matrix.Elimination.SolvePair](../Algorithms/Matrix/Elimination/SolvePair.lean) | `Elimination.pair_cubic` | Two right-hand sides, one inverse, 48n³+51n²+31n+60. |
| [Algorithms.Matrix.Elimination.BatchSolve](../Algorithms/Matrix/Elimination/BatchSolve.lean) | `Elimination.Batch.solves`, `Elimination.Batch.prepare`, `Elimination.Batch.run`, `Elimination.Batch.work` | A⁻¹B for k columns, O(1+n³+nk(n+1)). For all three solve routes the equation requires a unit determinant. [Batch cases](../Tests/Matrix/Elimination/Batch.lean). |
| [Algorithms.Matrix.Elimination.Gram](../Algorithms/Matrix/Elimination/Gram.lean) | `Dense.gramFlag_eq_one`, `Dense.gram_work` | Row independence of m×n input via AAᵀ, O(1+mn+m²n+m³). [Rank cases](../Tests/Matrix/Elimination/Gram.lean). |
| [Algorithms.Matrix.Rational.Matrix](../Algorithms/Matrix/Rational/Matrix.lean) | `Rational.inverse_work`, `Rational.solve_work`, `Rational.pair_work`, `Rational.rank_work` | Corresponding rational programs with the same instruction charges. See [bit complexity](#bit-complexity) for other cost models. |

## Randomized verification

Open `MatrixAlgorithms`. For square n×n matrices the verifier checks A(Bx)=Cx
on blocks of n bits. Let f=27n²+51n+53. A correct product always passes.
For a false product and a uniform tape of at least kn bits, false acceptance
has probability ≤ 2⁻ᵏ. [Use both the error and expectation](../Tests/Matrix/Randomized.lean).

| Module | Try with `#check` | Which work is charged |
|---|---|---|
| [Algorithms.Matrix.Freivalds.Work](../Algorithms/Matrix/Freivalds/Work.lean) | `Freivalds.verify_call`, `Freivalds.verify_run`, `Freivalds.verify_work` | Supplied tape, r ≤ k trials actually reached. rn bits read and 20+rf instructions. [Early exit](../Tests/Matrix/Freivalds.lean). |
| [Algorithms.Matrix.Freivalds.Law](../Algorithms/Matrix/Freivalds/Law.lean) | `Freivalds.realization`, `Freivalds.expected` | Fair supplied tape. Expected verification budget ≤ 20+2f on false products. |
| [Algorithms.Matrix.Freivalds.Supply](../Algorithms/Matrix/Freivalds/Supply.lean) | `Freivalds.supplied`, `Freivalds.expected_supplied` | WordRAM fills all kn bits before the shared-buffer verifier starts. Add 6kn+7 even on early rejection. [Both machines](../Tests/Matrix/FreivaldsSupply.lean). |

## Graph algorithms

Open `GraphAlgorithms`. Here n counts vertices and m stored edges.
The [energy client](../Tests/Graph/Energy.lean) uses the same scan
for the quadratic form and for capacity. [Assembled queries](../Tests/Graph/Edges.lean)
cover incidence, its transpose, degrees and the Laplacian. For exact responses, refinement
and sampled elimination see the [graph guide](../Algorithms/Graph/README.md).

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Algorithms.Graph.Energy.Work](../Algorithms/Graph/Energy/Work.lean) | `energy_call`, `energy_run`, `energy_work`, `Cut.capacity_work` | xᵀLx or capacity from membership, 17m+12. A live output pointer costs 17m+13 in the block. |
| [Algorithms.Graph.Cut.Score](../Algorithms/Graph/Cut/Score.lean) | `Cut.score_run`, `Cut.score_work` | Proper cut, also return balance and expansion, 17m+6n+25. [Examples](../Tests/Graph/Cut.lean). |
| [Algorithms.Graph.Energy.Flow](../Algorithms/Graph/Energy/Flow.lean) | `flowEnergy_work` | Sum resistance times squared flow from two vectors, 10m+11. [Example](../Tests/Graph/FlowEnergy.lean). |
| [Algorithms.Graph.Incidence.Incidence](../Algorithms/Graph/Incidence/Incidence.lean) | `Edges.incidence_work` | Oriented edge differences Bx, 14m+22. |
| [Algorithms.Graph.Incidence.Transpose](../Algorithms/Graph/Incidence/Transpose.lean) | `Edges.transpose_work` | Accumulate Bᵀy, 4n+23m+29. |
| [Algorithms.Graph.Incidence.Degree](../Algorithms/Graph/Incidence/Degree.lean) | `Edges.degree_work` | Weighted degrees, both ends counted, 4n+22m+26. |
| [Algorithms.Graph.Incidence.Laplacian](../Algorithms/Graph/Incidence/Laplacian.lean) | `Edges.lap_work` | Lx from edges, 4n+38m+29. |
| [Algorithms.Laplacian.Solve.Solver.ShiftedLaplacian](../Algorithms/Laplacian/Solve/Solver/ShiftedLaplacian.lean) | `ShiftedLap.action`, `ShiftedLap.solve_time` | Diagonally preconditioned shifted Laplacian, 23+k(54m+67n+278). |
| [Algorithms.Laplacian.Solve.Solver.Work](../Algorithms/Laplacian/Solve/Solver/Work.lean) | `Solver.refinement`, `Solver.work` | Supported graph and consistent right-hand side. Pay preparation, O(n+1) setup and k times a correction plus O(n+m+1). [Projection solver](../Algorithms/Laplacian/Solve/Solver/Projection.lean). |
| [Algorithms.Laplacian.Solve.Smoothing.Work](../Algorithms/Laplacian/Solve/Smoothing/Work.lean) | `Smoothing.program_run`, `Smoothing.program_error`, `Smoothing.linear` | Graph smoothing from raw graph and signal, 15n+22m+49+k(19n+38m+30). [One step](../Tests/Laplacian/Smoothing.lean). |
| [Algorithms.Graph.Sweep.Work](../Algorithms/Graph/Sweep/Work.lean) | `Sweep.valid`, `Sweep.work`, `Sweep.scored_work` | Optimal threshold cut for a nonconstant signal, O(m+n log n). [Tie handling](../Tests/Graph/Sweep.lean). |
| [Algorithms.Laplacian.Schur.Coalesce.Work](../Algorithms/Laplacian/Schur/Coalesce/Work.lean) | `Coalesce.work` | Combine parallel edges in O(n²+m+1). [Example](../Tests/Laplacian/Coalesce.lean). |
| [Algorithms.Laplacian.Schur.Machine.Work](../Algorithms/Laplacian/Schur/Machine/Work.lean) | `Schur.Machine.solve_work` | Exact consistent network system under `Network`, including singular systems. O(n³+m+1) with `System.size`. |
| [Algorithms.Graph.Electrical.Probe.Work](../Algorithms/Graph/Electrical/Probe/Work.lean) | `Electrical.Probe.work` | Response table with q probes, O(n³+m+qn²+mq+q+1). |
| [Algorithms.Graph.Electrical.Power.Work](../Algorithms/Graph/Electrical/Power/Work.lean) | `Electrical.Power.execute`, `Electrical.Power.work` | Repeated electrical response with cap r, O(n³+m+r(n²+1)+1). [Example](../Tests/Graph/Power.lean). |
| [Algorithms.Laplacian.Factor.Storage.Certified](../Algorithms/Laplacian/Factor/Storage/Certified.lean) | `Elim.Incidence.Machine.measured`, `Elim.Incidence.Machine.log_builder` | Positive shifts and supplied finite-law samples. Expected cost from `measured`, failure ≤ 1/k with enough copies and k positive. [Builder example](../Tests/Laplacian/Builder.lean). |

## Laplacian solver results

Open `GraphAlgorithms` for the numbered results. For descriptive names see the [solver guide](../Algorithms/Laplacian/README.md).

| Import | Try with `#check` | Guarantee |
|---|---|---|
| [Algorithms.Laplacian.Results.LowDegree](../Algorithms/Laplacian/Results/LowDegree.lean) | `Elim.Incidence.Machine.Exact.theoremB1`, `Elim.Incidence.Machine.Exact.LowPivot.Result.word_time` | [Low-degree factorization](EXACT_RANDOMNESS.md#appendix-b-and-the-low-degree-builder) with deterministic sparsity and a joint accuracy and deadline guarantee. [Regression proofs](../Tests/Laplacian/Online.lean). |
| [Algorithms.Laplacian.Results.KyngSachdeva](../Algorithms/Laplacian/Results/KyngSachdeva.lean) | `Elim.Incidence.Machine.Exact.theorem31`, `Elim.Incidence.Machine.Exact.theorem11`, `Elim.Incidence.Machine.Exact.theorem12`, `Elim.Incidence.Machine.Exact.iteration12`, `Elim.Incidence.Machine.Exact.solver_cost` | [Exact adaptive Kyng–Sachdeva](EXACT_RANDOMNESS.md) from fresh words or fair bits, including computed parameters, expected costs and a bounded driver. [Regression proofs](../Tests/Laplacian/Online.lean). |
| [Algorithms.Laplacian.Variants.Grid.Public](../Algorithms/Laplacian/Variants/Grid/Public.lean) | `Elim.Incidence.Machine.Stream.solve_words`, `Elim.Incidence.Machine.Stream.solve_bits`, `Elim.Incidence.Machine.Stream.solve_space` | Kyng–Sachdeva from discrete randomness with joint error, runtime and workspace guarantees. [Examples](../Tests/Laplacian/Discrete.lean). |
| [Algorithms.Laplacian.Variants.Tickets.Radix.Connected](../Algorithms/Laplacian/Variants/Tickets/Radix/Connected.lean) | `Elim.Incidence.Machine.Radix.paper_factor`, `Elim.Incidence.Machine.Radix.paper_solve` | [Kyng–Sachdeva](KYNG_SACHDEVA.md) with supplied radix tickets. Connected graph and zero-sum demand, expected and high-probability O(m log³ n (1+p)) steps for p bits of relative energy accuracy at polynomial confidence. [Examples](../Tests/Laplacian/Laplacian.lean). |

## Sparsest cut

For uniform cut open `UniformCut`. A local optimum and a probabilistic
approximation are different conclusions. See the [uniform guide](../Algorithms/Cut/Uniform/README.md)
and [sparse solver notes](history/SPARSE_SOLVER.md) for the representations.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Algorithms.Cut.Uniform.Score.List](../Algorithms/Cut/Uniform/Score/List.lean) | `RAM.scoreList_work` | Valid listed side on n vertices and m edges. Build membership and score in O(n+m+1). [Example](../Tests/Cut/Uniform/Cuts.lean). |
| [Algorithms.Cut.Uniform.LocalSearch.PassWork](../Algorithms/Cut/Uniform/LocalSearch/PassWork.lean) | `RAM.Improve.call`, `RAM.Improve.run` | One in-place pass on a valid cut, 17m+6n+32+n(17m+6n+44). |
| [Algorithms.Cut.Uniform.LocalSearch.Work](../Algorithms/Cut/Uniform/LocalSearch/Work.lean) | `RAM.Improve.correct`, `RAM.Improve.Search.run`, `RAM.Improve.Search.work` | Repeat to local optimality. For r improving passes and P=n(17m+6n+44)+4, pay 17m+6n+31+P+r(P+2). [Client](../Tests/Cut/Uniform/LocalSearch.lean). |
| [Algorithms.Cut.Uniform.Reference.Policy](../Algorithms/Cut/Uniform/Reference/Policy.lean) | `RAM.reference` | Connected positive loop-free input, n≥2, m≤n². O(√log n) approximation with failure ≤ n⁻ᶜ. The policy limit ≤ 5n³⁹ counts rounds. |
| [Algorithms.Cut.Uniform.Game.MeasuredWork](../Algorithms/Cut/Uniform/Game/MeasuredWork.lean) | `Game.verified` | Conditional work of the fast reduction under routing, setup and solve hypotheses. The general planner and continuous draws remain outside the RAM costs. |
| [Algorithms.Cut.Uniform.Solver.NearLinearWork](../Algorithms/Cut/Uniform/Solver/NearLinearWork.lean) | `RAM.expected_near`, `RAM.nearWork` | Positive shifts and supplied tickets under the specified law. Expected checked trial ≤ 16,000,000 times `nearWork`. [Examples](../Tests/Cut/Uniform/NearLinear.lean). |
| [Algorithms.Cut.Uniform.Complexity.Theory.Capped](../Algorithms/Cut/Uniform/Complexity/Theory/Capped.lean) | `Work.capped` | Transfer to a causal approximate randomized solver under its numerical, success and time hypotheses. A tail bound alone does not implement a timeout. |

For nonuniform cut open `SC`. Here m counts
trials. See [the reduction guide](../Algorithms/Cut/Nonuniform/README.md) for the
input-height measure U, demand conditions and precision.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Algorithms.Cut.Nonuniform.Reduction.Theory.EndToEnd](../Algorithms/Cut/Nonuniform/Reduction/Theory/EndToEnd.lean) | `freeCut`, `fromBits`, `run`, `rounding_reduction` | Check components before rounding. Without a free cut, need a certified rational SDP point and fair bits for the guarantee. [Path trial](../Tests/Cut/Nonuniform/Rounding.lean). |
| [Algorithms.Cut.Nonuniform.Components.Work](../Algorithms/Cut/Nonuniform/Components/Work.lean) | `Scores.Component.work` | Find a free cut from weight matrices, O(n⁴+1). [Disconnected input](../Tests/Cut/Nonuniform/Components.lean). |
| [Algorithms.Cut.Nonuniform.Score.Work](../Algorithms/Cut/Nonuniform/Score/Work.lean) | `Scores.work` | Select the best eligible threshold from m score rows in 21+12n+m(17+21n+18n³). [Ties](../Tests/Cut/Nonuniform/Score.lean). |
| [Algorithms.Cut.Nonuniform.Batch.Work](../Algorithms/Cut/Nonuniform/Batch/Work.lean) | `BatchRAM.work` | Raw rational Gram data, entry bound, weights and tape. For symmetric PSD input at the stated height, ≤ 2000(U+1)⁶. [Batch example](../Tests/Cut/Nonuniform/Batch.lean). |
| [Algorithms.Cut.Nonuniform.Supply.Reduction](../Algorithms/Cut/Nonuniform/Supply/Reduction.lean) | `Tapes.reduction` | Conditional reduction with confidence t and failure ≤ 2⁻ᵗ. Add 6k+7 for k fair bits. Excludes SDP optimization and transfer between machines. |

## Matrix discrepancy

Open `MatrixDiscrepancy`. The [signing theorem](../Algorithms/Discrepancy/Signing/Theory/Existence.lean)
is independent of the implementation. The [arithmetic guide](../Algorithms/Discrepancy/README.md#what-is-timed)
lists the operands of each timed call.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Algorithms.Discrepancy.Rounding.RoundWork](../Algorithms/Discrepancy/Rounding/RoundWork.lean) | `Algorithm.Input.round_correct`, `Algorithm.Input.round_calls`, `Algorithm.Input.polynomial` | Gaussian-rational rounding. The stated search and update budget is polynomial in the algorithm limit. Trajectory data, potential evaluation and sign reconstruction are separate obligations. |
| [Algorithms.Discrepancy.Rounding.TrialTest](../Algorithms/Discrepancy/Rounding/TrialTest.lean) | `Algorithm.TrialTest.run`, `Algorithm.TrialTest.work` | Compare three supplied ordered-field operands in ≤ 12 steps. [Equality and rejection](../Tests/Discrepancy/TrialTest.lean). |
| [Algorithms.Discrepancy.Gaussian.Determinant.Work](../Algorithms/Discrepancy/Gaussian/Determinant/Work.lean) | `Gaussian.Exact.RAM.determinant_work` | Exact Gaussian-rational determinant, 16n³+35n+17. [Checks](../Tests/Discrepancy/Determinant.lean). |
| [Algorithms.Discrepancy.Gaussian.Inverse.Work](../Algorithms/Discrepancy/Gaussian/Inverse/Work.lean) | `Gaussian.Exact.RAM.Double.inverse_work` | Total inverse via doubled real dimension, 384n³+204n²+46n+46. |
| [Algorithms.Discrepancy.Gaussian.Interpolation.Work](../Algorithms/Discrepancy/Gaussian/Interpolation/Work.lean) | `Gaussian.Exact.RAM.Interpolation.coefficients_work` | Characteristic polynomial from raw entries in O(n⁴+1). |
| [Algorithms.Discrepancy.Gaussian.Taylor.Work](../Algorithms/Discrepancy/Gaussian/Taylor/Work.lean) | `Gaussian.Exact.RAM.Translate.decides`, `Gaussian.Exact.RAM.Translate.psd_work` | PSD decision on Hermitian input using the polynomial and quadratic translation. [Checks](../Tests/Discrepancy/Taylor.lean). |
| [Algorithms.Discrepancy.Gaussian.Dyadic.Work](../Algorithms/Discrepancy/Gaussian/Dyadic/Work.lean) | `Gaussian.Exact.RAM.Dyadic.execute`, `Gaussian.Exact.RAM.Dyadic.approximates` | Dyadic search, O(1+n⁴+H(n²+1)+H²) at height H. Approximation requires nonzero PSD input. |

## Bit complexity

Open `BitComplexity`. The [comparison](../Algorithms/Matrix/DotProduct/README.md#comparing-the-two-tape-algorithms)
explains the two input formats. The bit budget for one encoding does not
include conversion from the other.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Algorithms.Matrix.DotProduct.Theory.IntegerDot](../Algorithms/Matrix/DotProduct/Theory/IntegerDot.lean) | `IntegerDot.Small`, `IntegerDot.partialSum`, `IntegerDot.fits` | Magnitudes < 2ᵇ. Signed partial sums fit 2b+⌈log₂(n+1)⌉+2 bits. |
| [Algorithms.Foundations.Arithmetic.Fraction](../Algorithms/Foundations/Arithmetic/Fraction.lean) | `Fraction.Fits.div_bound`, `Fraction.growth_bits` | Unreduced division uses b+c bits for b- and c-bit operands. [Total division](../Tests/Bits/Fractions.lean). |
| [Algorithms.Matrix.DotProduct.Streaming.TapeDot](../Algorithms/Matrix/DotProduct/Streaming/TapeDot.lean) | `Bit.tapeDot` | Signed stream and six blank work tapes, ≤ 146(n+1)(b+⌈log₂(n+2)⌉)² ticks. |
| [Algorithms.Machine.Compilation.RAM.SizeBound](../Algorithms/Machine/Compilation/RAM/SizeBound.lean) | `Wire.RAM.transfer`, `Wire.RAM.table_time` | Simulate a successful rational execution. The structural bound includes store lengths, wire sizes and execution length. [Wire examples](../Tests/Bits/Wire.lean). |
| [Algorithms.Matrix.DotProduct.Time](../Algorithms/Matrix/DotProduct/Time.lean) | `Wire.RAM.compiledDot`, `Wire.RAM.twoMachines` | Raw encoded vectors, time `dotTime n b` including lookup and halt. |

## Machine proofs

Open `RAMLib`. Follow [negation](../Algorithms/Machine/Algebraic/Negation.lean) for a
first proof and the [RAM guide](../Algorithms/Machine/README.md) for scratch, width,
sampler and register conventions.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Algorithms.Machine.Algebraic.Negation](../Algorithms/Machine/Algebraic/Negation.lean) | `Algebraic.Negation.program_spec`, `Algebraic.Negation.opposite_work` | Load, negate, store and halt. Four instructions. |
| [Algorithms.Machine.Algebraic.Routine](../Algorithms/Machine/Algebraic/Routine.lean) | `Routine.andThen`, `Routine.via`, `Routine.run`, `Routine.work` | For compatible representations, add costs on successive values. Charge adapters separately. One final halt. |
| [Algorithms.Machine.RAM.Loop](../Algorithms/Machine/RAM/Loop.lean) | `Realizes.loop`, `Realizes.foldRange` | Supply invariant and step contract. Charge actual step prices, tests and back jumps. |
| [Algorithms.Machine.RAM.Recursion](../Algorithms/Machine/RAM/Recursion.lean) | `Realizes.tailRec` | Strict rank decrease, block budget sums step+2 then adds 2 for exit. |
| [Algorithms.Machine.IntegerSearch.Rounded](../Algorithms/Machine/IntegerSearch/Rounded.lean) | `Algebraic.IntegerSearch.ceil_spec`, `Algebraic.IntegerSearch.sqrt_spec` | Natural ceiling or integer square root of a natural input. Exact block costs `ceilCost` and `sqrtCost` logarithmic in the result plus two. |
| [Algorithms.Machine.Denominator.Work](../Algorithms/Machine/Denominator/Work.lean) | `Algebraic.Denominator.work` | Reduced denominator from one rational cell. O((b+1)²) for b=⌈log₂ max(⌈abs(x)⌉,den(x))⌉. |
| [Algorithms.Machine.Randomness.Online.Expectation](../Algorithms/Machine/Randomness/Online/Expectation.lean) | `Online.Contract`, `Online.expected`, `Online.AverageTime.expected` | [Clocked execution and limiting costs](EXACT_RANDOMNESS.md#clocked-execution) with independent random requests. |
| [Algorithms.Machine.Randomness.Online.Weighted.Cost](../Algorithms/Machine/Randomness/Online/Weighted/Cost.lean) | `Online.Weighted.contract`, `Online.Weighted.probability` | Exact weighted choice from a cumulative array, with variable consumption and a finite deadline bound. |
| [Algorithms.Machine.Randomness.Sampling.SharedTape](../Algorithms/Machine/Randomness/Sampling/SharedTape.lean) | `Tape.supply`, `Tape.delivered` | Starting with zero register and length k at address zero, produce k shared fair bits in 6k+7. |
| [Algorithms.Machine.Randomness.Sampling.Words.Client](../Algorithms/Machine/Randomness/Sampling/Words/Client.lean) | `Words.Client.verify`, `Words.Client.event` | [Randomized RAM guide](DISCRETE_RANDOMNESS.md). Packed source, clocked program, joint failure, mean time and query count. |
| [Algorithms.Machine.Randomness.Sampling.Prefix](../Algorithms/Machine/Randomness/Sampling/Prefix.lean) | `Adaptive.law`, `Random.Partition.draw_exact`, `Random.Partition.expected_queries` | Adaptive sampling with an actual query counter. |
| [Algorithms.Machine.Randomness.Sampling.Weighted.Law](../Algorithms/Machine/Randomness/Sampling/Weighted/Law.lean) | `Weighted.runs`, `Weighted.exhaustion`, `Weighted.exact_law` | Weighted sampling from generated words with explicit exhaustion. |
| [Algorithms.Machine.Memory.Peak](../Algorithms/Machine/Memory/Peak.lean) | `Clock.loop`, `Clock.Local.finish` | Peak storage in assembled programs, including temporary writes. |
| [Algorithms.Machine.Randomness.Sampling.Law](../Algorithms/Machine/Randomness/Sampling/Law.lean) | `Sampler.realization`, `Sampler.failure_bound`, `Sampler.expected_time` | Positive range and enough uniform bits for k attempts. Failure ≤ 2⁻ᵏ. Expected consumer budget ≤ 36+18·width(n). [Examples](../Tests/Foundations/Sampling.lean). |

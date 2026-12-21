# Topic index

[Pure results](#mathematics) · [Vectors](#vectors-and-order-statistics) · [Matrices](#matrix-operations) · [Operators](#operator-queries) · [Solvers](#linear-systems-and-optimization) · [Randomness](#randomized-verification) · [Graphs](#graph-algorithms) · [Cut](#sparsest-cut) · [Signing](#matrix-discrepancy) · [Bits](#bit-complexity) · [RAM](#machine-proofs)

Use the import printed in the mathematics table. For the other tables,
prefix the module with the library named above the table. Open the library
namespace, except that `Discrepancy` uses `MatrixDiscrepancy` and
`NonuniformCut` uses `SC`. To see the type of an operation, try its
second-column name in a file like this one.

```lean
import MatrixAlgorithms.COO.MulVec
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

These imports avoid RAM machines. No width, cost or representation hypothesis
enters these results. Use the library prefix printed in this table.

| Import | Try with `#check` | Statement and hypotheses |
|---|---|---|
| [MatrixAlgorithms.Vector.Basic](../MatrixAlgorithms/Vector/Basic.lean) | `Vector.inner`, `Vector.squaredDistance_eq`, `Vector.weightedSquares` | Finite sums on two real vectors of common length, including zero. |
| [MatrixAlgorithms.Dense.Basic](../MatrixAlgorithms/Dense/Basic.lean) | `Dense.mulVec_eq` | Rectangular product as a list of row dot products. |
| [MatrixAlgorithms.COO.Basic](../MatrixAlgorithms/COO/Basic.lean) | `COO.mul_apply`, `COO.matrix_swap` | Sum stored contributions, or transpose by swapping row and column indices. |
| [MatrixAlgorithms.Flat](../MatrixAlgorithms/Flat.lean) | `Dense.flat_apply`, `Dense.mul` | Row-major indexing and multiplication of compatible tables. |
| [MatrixAlgorithms.Median](../MatrixAlgorithms/Median.lean) | `Tournament.sorted_middle`, `Tournament.middle_pair_pair` | Read the upper median from a sorted permutation, including ties. |
| [MatrixAlgorithms.Elimination.Basic](../MatrixAlgorithms/Elimination/Basic.lean) | `Elimination.solution`, `Elimination.Batch.solves` | Total inverse convention. A unit determinant gives a solution for every column. |
| [MatrixAlgorithms.GaussJordan](../MatrixAlgorithms/GaussJordan.lean) | `Elimination.gaussJordan_eq`, `Elimination.nonsingular_iff` | Ordered-field elimination computes the total inverse and detects invertibility. |
| [MatrixAlgorithms.Rank](../MatrixAlgorithms/Rank.lean) | `row_gram_iff`, `Dense.gramFlag_eq_one` | The Gram determinant tests row independence over an ordered field. |
| [MatrixAlgorithms.Convergence](../MatrixAlgorithms/Convergence.lean) | `richardson`, `Richardson.convergence` | Given a solution and contraction factor ρ, the error is at most ρᵏ times the initial error. [Positive diagonal example](../MatrixAlgorithms/Tests/Convergence.lean). |
| [MatrixAlgorithms.Normal](../MatrixAlgorithms/Normal.lean) | `normal_apply` | Action of AᵀDA + μI for a rectangular A. |
| [MatrixAlgorithms.BoxQuadratic](../MatrixAlgorithms/BoxQuadratic.lean) | `Box.Curvature`, `Box.accuracy` | Feasible start, positive smoothness bound and tolerance. Compare the final objective with every feasible point. |
| [MatrixAlgorithms.SparseFactor](../MatrixAlgorithms/SparseFactor.lean) | `SparseFactor.run`, `SparseFactor.Good` | Ordered edits and the factor quality predicate used for error estimates. |
| [MatrixAlgorithms.Freivalds](../MatrixAlgorithms/Freivalds.lean) | `Freivalds.complete`, `Freivalds.sound`, `Freivalds.mean_rounds` | Exact acceptance, one-sided error and mean trial count on a uniform bit tape. |
| [GraphAlgorithms.Basic](../GraphAlgorithms/Basic.lean) | `Graph.lap_apply`, `Graph.energy_eq` | Nonnegative edge weights. Loops, parallel edges and isolates are allowed. |
| [GraphAlgorithms.Cut](../GraphAlgorithms/Cut.lean) | `Cut.energy_eq_capacity`, `Cut.balance_pos` | Boundary weight from an indicator and the criterion for positive balance. |
| [GraphAlgorithms.Energy.Basic](../GraphAlgorithms/Energy/Basic.lean) | `energy`, `EnergyInput.complete`, `Cut.membership` | The full sum of weighted squared edge differences equals the quadratic form. Use the indicator vector for a cut. |
| [UniformCut.LocalMinimum](../UniformCut/LocalMinimum.lean) | `RAM.Improve.correct` | For a valid starting cut, no valid single flip improves the final score. |
| [NonuniformCut.Graph](../NonuniformCut/Graph.lean) | `graph_integrality_gap` | Edge-list version of the nonuniform cut gap, with positive demand as in the theorem. |
| [Discrepancy.Existence](../Discrepancy/Existence.lean) | `signing_operatorNorm` | Hermitian family of rank ≤ r, r ≥ 1, starting point in the cube. [Zero start](../Discrepancy/Tests/Signing.lean). |

## Vectors and order statistics

Use `MatrixAlgorithms`. Start with the [reduction client](../MatrixAlgorithms/Tests/Reduction.lean).
For a certified scalar expression `e` of price b, `e.sum_call` reads live
vectors at arbitrary bases in ≤ (b+8)n+4 steps. `e.sum_time` adds setup and
output. `e.sum_run` includes halt and `e.sum_work` exports the linear bound.

| Module | Try with `#check` | Operation and cost |
|---|---|---|
| [Vector.Reduction](../MatrixAlgorithms/Vector/Reduction.lean) | `Scalar.sum_call`, `Scalar.sum_run`, `Scalar.sum_work`, `Vector.product`, `Vector.differenceSquared`, `Vector.weightedSquare` | Sum a binary expression in (b+8)n+11. Dot product 9n+11. Squared distance or weighted squares 10n+11. |
| [VectorWork](../MatrixAlgorithms/VectorWork.lean) | `Vector.add_work`, `Vector.diagonal_work`, `Vector.scale_work` | Overwrite the first vector. Addition and diagonal multiplication 10n+9, scalar multiplication 8n+9. [Empty inputs](../MatrixAlgorithms/VectorChecks.lean). |
| [Vector.LowerBound](../MatrixAlgorithms/Vector/LowerBound.lean) | `Vector.dot_not_free`, `Vector.add_not_free` | No block can realize either operation for all encoded pairs in zero steps, even before halt. |
| [VectorCompose](../MatrixAlgorithms/VectorCompose.lean) | `Vector.add_exact`, `Vector.twice_work`, `Vector.square_work`, `Vector.squared_work` | Addition exactly 10n+9. Compute x+2y in 20n+12, ‖x‖² in 7n+9, ‖x+y‖² in 17n+14. [Examples](../MatrixAlgorithms/VectorChecks.lean). |
| [Pointwise](../MatrixAlgorithms/Pointwise.lean) | `Vector.zip_step`, `Vector.zip_work`, `Vector.div_work` | Paired update (b+9)n+9. Subtraction costs one scalar instruction, min/max two, total division four. [Zero divisor](../MatrixAlgorithms/Tests/Pointwise.lean). |
| [Reciprocal](../MatrixAlgorithms/Reciprocal.lean) | `Vector.reciprocal_work` | Total reciprocals in place, 12n+7. Zero maps to zero. |
| [Normalize](../MatrixAlgorithms/Normalize.lean) | `Vector.normalize_spec` | Divide by the sum with total division. Live block 14n+15. |
| [StoredPair](../MatrixAlgorithms/StoredPair.lean) | `Pipeline.mapSum`, `Pipeline.time`, `Pipeline.fusion`, `Pipeline.reload_time` | Map then reduce with prices b,c in (b+c+17)n+14. Fusion saves 9n+3 in the budget. [Worked proof](../MatrixAlgorithms/Tutorial.lean). |
| [Total](../MatrixAlgorithms/Total.lean) | `Vector.total_work` | Sum a list, 6n+9. |
| [Fold](../MatrixAlgorithms/Fold.lean) | `Vector.fold_work` | Left fold from zero, (b+5)n+9 for a certified binary block fitting the label bound. |
| [Extrema](../MatrixAlgorithms/Extrema.lean) | `Extrema.minimum_work`, `Extrema.maximum_work` | Nonempty input, 7n+2. |
| [IndexedWork](../MatrixAlgorithms/IndexedWork.lean) | `Indexed.gather_work`, `Indexed.scatter_work` | m valid indices. Gather in 9m+10, add into an existing vector in 11m+12. [Repeated indices](../MatrixAlgorithms/IndexedChecks.lean). |
| [WeightedScatter](../MatrixAlgorithms/WeightedScatter.lean) | `Indexed.weighted_work` | Initialize n zeros before adding m contributions, 4n+11m+18. [Repeated keys](../MatrixAlgorithms/IndexedChecks.lean). |
| [Sort](../MatrixAlgorithms/Sort.lean) | `Tournament.correct`, `Tournament.run`, `Tournament.work` | Sorted permutation and inverse, ties allowed. 24+59n+19n⌊log₂ n⌋. |
| [MedianWork](../MatrixAlgorithms/MedianWork.lean) | `Tournament.medians`, `Tournament.median_work` | Upper median per row, zero for empty rows. 16+m(sortTime(n)+12). |

## Matrix operations

Use `MatrixAlgorithms`. The [sparse client](../MatrixAlgorithms/Tests/Sparse.lean)
and [dense client](../MatrixAlgorithms/Tests/Dense.lean) use the same naming
scheme for m rows and n columns. For COO, z counts **stored entries**, including
zeros and repetitions. The [live example](../MatrixAlgorithms/Tests/LiveProduct.lean)
extracts the frame and count from the same execution.

| Module | Try with `#check` | Representation and cost |
|---|---|---|
| [COO.MulVec](../MatrixAlgorithms/COO/MulVec.lean) | `COO.mulVec_eq`, `COO.mulVec_call`, `COO.mulVec_exact`, `COO.mulVec_time`, `COO.mulVec_run`, `COO.mulVec_work` | Three coordinate arrays and x. Exactly 4m+16z+24 in the block and 4m+16z+25 through halt. O(m+z+1) work, width includes n. |
| [Dense.MulVec](../MatrixAlgorithms/Dense/MulVec.lean) | `Dense.mulVec_eq`, `Dense.mulVec_call`, `Dense.mulVec_time`, `Dense.mulVec_run`, `Dense.mulVec_work` | x followed by length-prefixed rows. m(9n+11)+16. |
| [Transpose](../MatrixAlgorithms/Transpose.lean) | `COO.transpose_work` | Copy a coordinate table in transposed order, 21z+49. Use `COO.swap` for a mathematical view. |
| [DenseArithmetic](../MatrixAlgorithms/DenseArithmetic.lean) | `Dense.add_work`, `Dense.scale_work` | Flat tables, in-place sum 10mn+10 or scale 8mn+10. |
| [DenseTranspose](../MatrixAlgorithms/DenseTranspose.lean) | `Dense.trans_work` | Transpose to a fresh flat table, 11mn+20. |
| [MatrixProduct](../MatrixAlgorithms/MatrixProduct.lean) | `Dense.Product.time`, `Dense.Product.mul_work` | Multiply flat m×n and n×k tables in 20mnk+4mk+33. [Empty and rectangular cases](../MatrixAlgorithms/ProductChecks.lean). |
| [Trace](../MatrixAlgorithms/Trace.lean) | `Dense.trace_work` | Diagonal sum on a flat n×n table, 8n+9. |
| [DenseBilinear](../MatrixAlgorithms/DenseBilinear.lean) | `Bilinear.dense_linear` | yᵀAx with length-prefixed rows, 9mn+20m+24. |
| [SparseBilinear](../MatrixAlgorithms/SparseBilinear.lean) | `Bilinear.sparse_linear` | yᵀAx with COO entries, 13m+16z+33. [Examples](../MatrixAlgorithms/BilinearChecks.lean). |
## Operator queries

Use `MatrixAlgorithms`. A [client](../MatrixAlgorithms/Tests/Composite.lean) composes
a dense matrix with a sparse one. Given `A : Plan F` and `B : Plan G`,
write `A.comp B` and supply `Chain.of a b`. The inner query B receives x.
A receives the result Bx. Query prices may depend on the actual vector.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Operator.Family](../MatrixAlgorithms/Operator/Family.lean) | `Operator.Family.correct`, `Operator.unit`, `Operator.diagonal`, `Operator.rows`, `Operator.triples` | Stored leaves, m outputs. Block prices 7m+3, 10m+4, m(9n+11)+7 and 4m+16z+15 respectively. |
| [Application](../MatrixAlgorithms/Application.lean) | `Operator.Application.result`, `Operator.Application.run`, `Operator.Application.work` | One stored leaf with price M, pre-encoded input. Block M+10, through halt M+11 with fitting labels. [Graph queries](../GraphAlgorithms/Checks.lean). |
| [OperatorService](../MatrixAlgorithms/OperatorService.lean) | `Operator.Implements.query`, `Operator.Implements.query_writes`, `Operator.twoQueries` | Persistent storage. Live block adds 4 per query. To apply a square operator twice with a paid copy, add 7n+14 to the two prices. [Live neighbor](../MatrixAlgorithms/Tests/OperatorService.lean). |
| [Operator.Plans](../MatrixAlgorithms/Operator/Plans.lean) | `Operator.Family.plan`, `Operator.Plan.comp`, `Operator.Chain.of`, `Operator.Plan.action_comp`, `Operator.Plan.cost_comp`, `Operator.Plan.query_call`, `Operator.Plan.query_run`, `Operator.Plan.query_work` | Lift a leaf at zero extra query cost. Composition costs the sum of both prices plus 7m+60. Encoded call adds 13, through halt 14. |
| [Operator.Plans](../MatrixAlgorithms/Operator/Plans.lean) | `Operator.Plan.add`, `Operator.Plan.scale`, `Operator.Plan.shift`, `Operator.shiftInput`, `Operator.Plan.cost_shift` | Addition, scaling and square shift add 10m+59, 8m+26 and 25m+88 respectively. |
| [Operator.Normal](../MatrixAlgorithms/Operator/Normal.lean) | `Operator.weightedNormal`, `Operator.weights`, `Operator.Plan.cost_sandwich` | Share forward and reverse storage. Prove that the reverse acts as transpose for the normal matrix interpretation. Charge both calls, diagonal, copies and shift. |
| [Shared](../MatrixAlgorithms/Shared.lean) | `Shared.result`, `Shared.once`, `Shared.work` | Compute (‖Ax‖², Ax+y) from one product. Block price M+17m+30 for query price M. [Memory cases](../MatrixAlgorithms/SharedChecks.lean). |

## Linear systems and optimization

Use `MatrixAlgorithms`. For an unknown iteration count supplied at runtime,
use the [plan solver](../MatrixAlgorithms/Tests/Iteration.lean). The solver
returns the vector after k iterations. The error estimate needs a solution and
a contraction. Positive definiteness plays no role in the execution proof.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Solver.Richardson](../MatrixAlgorithms/Solver/Richardson.lean) | `Solver.diagonalProblem`, `Solver.solve`, `Solver.solve_eq`, `Solver.convergence`, `Solver.solve_call`, `Solver.solve_run`, `Solver.solve_time`, `Solver.solve_work` | x ↦ x + ηB(b−Ax). For query bounds T,U, 23+k(T+U+21n+33). Use `Solver.envelope` for bounds only on the trajectory. |
| [Preconditioners](../MatrixAlgorithms/Preconditioners.lean) | `Preconditioned.solve_run`, `Preconditioned.dense_bound`, `Preconditioned.sparse_bound` | Two leaves with explicit buffer reuse. For a diagonal preconditioner, 23+k(9n²+42n+34) dense or 23+k(35n+16z+42) COO. [Examples](../MatrixAlgorithms/PreconditionedChecks.lean). |
| [RichardsonWork](../MatrixAlgorithms/RichardsonWork.lean) | `Richardson.solve_run`, `Richardson.zero_steps`, `Richardson.solve_approx`, `Richardson.solve_work` | Dedicated dense identity correction, 22+k(9n²+39n+21). The big-O theorem takes a schedule. [Half steps](../MatrixAlgorithms/RichardsonChecks.lean). |
| [NormalWork](../MatrixAlgorithms/NormalWork.lean) | `Normal.action`, `Normal.solve_time`, `Normal.error` | Shifted COO normal system with diagonal preconditioner, 23+k(21m+67n+32z+282). [Repeated entries](../MatrixAlgorithms/NormalChecks.lean). |
| [FactorWork](../MatrixAlgorithms/FactorWork.lean) | `Preconditioned.factored_time`, `Preconditioned.factored_bound`, `Preconditioned.energy_run` | Supplied factor with q ordered edits, 23+k(45n+16z+34q+68). Energy estimate needs a symmetric matrix, good positive factor, zero start, unit rate and k=4p. [Example](../MatrixAlgorithms/FactorChecks.lean). |
| [ProjectedWork](../MatrixAlgorithms/ProjectedWork.lean) | `Projected.Problem.accurate`, `Projected.Problem.work`, `Projected.sparse` | Box-constrained quadratic, L, ε positive. Feasible start and curvature give ε accuracy. Includes computing k, 10n+39+k(T+50n+42). [COO proof](../MatrixAlgorithms/Tests/Box.lean). |
| [Inverse](../MatrixAlgorithms/Inverse.lean) | `Elimination.invert`, `Elimination.inverse_time`, `Elimination.inverse_cubic` | Total inverse of a flat square table, 48n³+23n²+23n+36. [Singular case](../MatrixAlgorithms/InverseChecks.lean). |
| [SolveWork](../MatrixAlgorithms/SolveWork.lean) | `Elimination.solution`, `Elimination.solve_cubic` | A⁻¹b, 48n³+37n²+27n+41. |
| [SolvePair](../MatrixAlgorithms/SolvePair.lean) | `Elimination.pair_cubic` | Two right-hand sides, one inverse, 48n³+51n²+31n+60. |
| [BatchSolve](../MatrixAlgorithms/BatchSolve.lean) | `Elimination.Batch.solves`, `Elimination.Batch.prepare`, `Elimination.Batch.run`, `Elimination.Batch.work` | A⁻¹B for k columns, O(1+n³+nk(n+1)). For all three solve routes the equation requires a unit determinant. [Batch cases](../MatrixAlgorithms/BatchChecks.lean). |
| [Gram](../MatrixAlgorithms/Gram.lean) | `Dense.gramFlag_eq_one`, `Dense.gram_work` | Row independence of m×n input via AAᵀ, O(1+mn+m²n+m³). [Rank cases](../MatrixAlgorithms/GramChecks.lean). |
| [RationalMatrix](../MatrixAlgorithms/RationalMatrix.lean) | `Rational.inverse_work`, `Rational.solve_work`, `Rational.pair_work`, `Rational.rank_work` | Corresponding rational programs with the same instruction charges. See [bit complexity](#bit-complexity) for other cost models. |

## Randomized verification

Use `MatrixAlgorithms`. For square n×n matrices the verifier checks A(Bx)=Cx
on blocks of n bits. Let f=27n²+51n+53. A correct product always passes.
For a false product and a uniform tape of at least kn bits, false acceptance
has probability ≤ 2⁻ᵏ. [Use both the error and expectation](../MatrixAlgorithms/Tests/Randomized.lean).

| Module | Try with `#check` | Which work is charged |
|---|---|---|
| [FreivaldsWork](../MatrixAlgorithms/FreivaldsWork.lean) | `Freivalds.verify_call`, `Freivalds.verify_run`, `Freivalds.verify_work` | Supplied tape, r ≤ k trials actually reached. rn bits read and 20+rf instructions. [Early exit](../MatrixAlgorithms/FreivaldsChecks.lean). |
| [FreivaldsLaw](../MatrixAlgorithms/FreivaldsLaw.lean) | `Freivalds.realization`, `Freivalds.expected` | Fair supplied tape. Expected verification budget ≤ 20+2f on false products. |
| [FreivaldsSupply](../MatrixAlgorithms/FreivaldsSupply.lean) | `Freivalds.supplied`, `Freivalds.expected_supplied` | WordRAM fills all kn bits before the shared-buffer verifier starts. Add 6kn+7 even on early rejection. [Both machines](../MatrixAlgorithms/FreivaldsSupplyChecks.lean). |

## Graph algorithms

Use `GraphAlgorithms`. Here n counts vertices and m stored edges.
The [energy client](../GraphAlgorithms/Tests/Energy.lean) uses the same scan
for the quadratic form and for capacity. [Assembled queries](../GraphAlgorithms/Checks.lean)
cover incidence, its transpose, degrees and the Laplacian. For exact responses, refinement
and sampled elimination see the [graph guide](../GraphAlgorithms/README.md).

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Energy](../GraphAlgorithms/Energy.lean) | `energy_call`, `energy_run`, `energy_work`, `Cut.capacity_work` | xᵀLx or capacity from membership, 17m+12. A live output pointer costs 17m+13 in the block. |
| [CutScore](../GraphAlgorithms/CutScore.lean) | `Cut.score_run`, `Cut.score_work` | Proper cut, also return balance and expansion, 17m+6n+25. [Examples](../GraphAlgorithms/CutChecks.lean). |
| [FlowEnergy](../GraphAlgorithms/FlowEnergy.lean) | `flowEnergy_work` | Sum resistance times squared flow from two vectors, 10m+11. [Example](../GraphAlgorithms/Tests/FlowEnergy.lean). |
| [Incidence](../GraphAlgorithms/Incidence.lean) | `Edges.incidence_work` | Oriented edge differences Bx, 14m+22. |
| [Endpoints](../GraphAlgorithms/Endpoints.lean) | `Edges.transpose_work` | Accumulate Bᵀy, 4n+23m+29. |
| [Degree](../GraphAlgorithms/Degree.lean) | `Edges.degree_work` | Weighted degrees, both ends counted, 4n+22m+26. |
| [Assembly](../GraphAlgorithms/Assembly.lean) | `Edges.lap_work` | Lx from edges, 4n+38m+29. |
| [ShiftedLap](../GraphAlgorithms/ShiftedLap.lean) | `ShiftedLap.action`, `ShiftedLap.solve_time` | Diagonally preconditioned shifted Laplacian, 23+k(54m+67n+278). |
| [SolverWork](../GraphAlgorithms/SolverWork.lean) | `Solver.refinement`, `Solver.work` | Supported graph and consistent right-hand side. Pay preparation, O(n+1) setup and k times a correction plus O(n+m+1). [Projection solver](../GraphAlgorithms/Solver/Projection.lean). |
| [SmoothingWork](../GraphAlgorithms/SmoothingWork.lean) | `Smoothing.program_run`, `Smoothing.program_error`, `Smoothing.linear` | Graph smoothing from raw graph and signal, 15n+22m+49+k(19n+38m+30). [One step](../GraphAlgorithms/SmoothingChecks.lean). |
| [SweepWork](../GraphAlgorithms/SweepWork.lean) | `Sweep.valid`, `Sweep.work`, `Sweep.scored_work` | Optimal threshold cut for a nonconstant signal, O(m+n log n). [Tie handling](../GraphAlgorithms/SweepChecks.lean). |
| [CoalesceWork](../GraphAlgorithms/CoalesceWork.lean) | `Coalesce.work` | Combine parallel edges in O(n²+m+1). [Example](../GraphAlgorithms/CoalesceChecks.lean). |
| [SchurWork](../GraphAlgorithms/SchurWork.lean) | `Schur.Machine.solve_work` | Exact consistent network system under `Network`, including singular systems. O(n³+m+1) with `System.size`. |
| [ProbeWork](../GraphAlgorithms/ProbeWork.lean) | `Electrical.Probe.work` | Response table with q probes, O(n³+m+qn²+mq+q+1). |
| [PowerWork](../GraphAlgorithms/PowerWork.lean) | `Electrical.Power.execute`, `Electrical.Power.work` | Repeated electrical response with cap r, O(n³+m+r(n²+1)+1). [Example](../GraphAlgorithms/PowerChecks.lean). |
| [SampleCertified](../GraphAlgorithms/SampleCertified.lean) | `Elim.Incidence.Machine.measured`, `Elim.Incidence.Machine.log_builder` | Positive shifts and supplied finite-law samples. Expected cost from `measured`, failure ≤ 1/k with enough copies and k positive. [Builder example](../GraphAlgorithms/BuilderChecks.lean). |

## Sparsest cut

For uniform cut use `UniformCut`. A local optimum and a probabilistic
approximation are different conclusions. See the [uniform guide](../UniformCut/README.md)
and [sparse solver notes](../SPARSE_SOLVER.md) for the representations.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [ListScore](../UniformCut/ListScore.lean) | `RAM.scoreList_work` | Valid listed side on n vertices and m edges. Build membership and score in O(n+m+1). [Example](../UniformCut/Checks.lean). |
| [ImproveWork](../UniformCut/ImproveWork.lean) | `RAM.Improve.call`, `RAM.Improve.run` | One in-place pass on a valid cut, 17m+6n+32+n(17m+6n+44). |
| [LocalSearch](../UniformCut/LocalSearch.lean) | `RAM.Improve.correct`, `RAM.Improve.Search.run`, `RAM.Improve.Search.work` | Repeat to local optimality. For r improving passes and P=n(17m+6n+44)+4, pay 17m+6n+31+P+r(P+2). [Client](../UniformCut/Tests/LocalSearch.lean). |
| [Reference](../UniformCut/Reference.lean) | `RAM.reference` | Connected positive loop-free input, n≥2, m≤n². O(√log n) approximation with failure ≤ n⁻ᶜ. The policy limit ≤ 5n³⁹ counts rounds. |
| [MeasuredWork](../UniformCut/MeasuredWork.lean) | `Game.verified` | Conditional work of the fast reduction under routing, setup and solve hypotheses. The general planner and continuous draws remain outside the RAM costs. |
| [NearLinearWork](../UniformCut/NearLinearWork.lean) | `RAM.expected_near`, `RAM.nearWork` | Positive shifts and supplied tickets under the specified law. Expected checked trial ≤ 16,000,000 times `nearWork`. [Examples](../UniformCut/NearLinearChecks.lean). |
| [Capped](../UniformCut/Capped.lean) | `Work.capped` | Transfer to a causal approximate randomized solver under its numerical, success and time hypotheses. A tail bound alone does not implement a timeout. |

For nonuniform cut use `NonuniformCut` and open `SC`. Here m counts
trials. See [the reduction guide](../NonuniformCut/README.md) for the
input-height measure U, demand conditions and precision.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [EndToEnd](../NonuniformCut/EndToEnd.lean) | `freeCut`, `fromBits`, `run`, `rounding_reduction` | Check components before rounding. Without a free cut, need a certified rational SDP point and fair bits for the guarantee. [Path trial](../NonuniformCut/Tests/Rounding.lean). |
| [ComponentWork](../NonuniformCut/ComponentWork.lean) | `Scores.Component.work` | Find a free cut from weight matrices, O(n⁴+1). [Disconnected input](../NonuniformCut/ComponentChecks.lean). |
| [ScoreWork](../NonuniformCut/ScoreWork.lean) | `Scores.work` | Select the best eligible threshold from m score rows in 21+12n+m(17+21n+18n³). [Ties](../NonuniformCut/ScoreExamples.lean). |
| [BatchWork](../NonuniformCut/BatchWork.lean) | `BatchRAM.work` | Raw rational Gram data, entry bound, weights and tape. For symmetric PSD input at the stated height, ≤ 2000(U+1)⁶. [Batch example](../NonuniformCut/BatchChecks.lean). |
| [ReductionRAM](../NonuniformCut/ReductionRAM.lean) | `Tapes.reduction` | Conditional reduction with confidence t and failure ≤ 2⁻ᵗ. Add 6k+7 for k fair bits. Excludes SDP optimization and transfer between machines. |

## Matrix discrepancy

Use `Discrepancy` and open `MatrixDiscrepancy`. The [signing theorem](../Discrepancy/Existence.lean)
is independent of the implementation. The [arithmetic guide](../Discrepancy/README.md#what-is-timed)
lists the operands of each timed call.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [RoundWork](../Discrepancy/RoundWork.lean) | `Algorithm.Input.round_correct`, `Algorithm.Input.round_calls`, `Algorithm.Input.polynomial` | Gaussian-rational rounding. The stated search and update budget is polynomial in the algorithm limit. Trajectory data, potential evaluation and sign reconstruction are separate obligations. |
| [TrialTest](../Discrepancy/TrialTest.lean) | `Algorithm.TrialTest.run`, `Algorithm.TrialTest.work` | Compare three supplied ordered-field operands in ≤ 12 steps. [Equality and rejection](../Discrepancy/Tests/TrialTest.lean). |
| [DetWork](../Discrepancy/DetWork.lean) | `Gaussian.Exact.RAM.determinant_work` | Exact Gaussian-rational determinant, 16n³+35n+17. [Checks](../Discrepancy/DetChecks.lean). |
| [RealifyWork](../Discrepancy/RealifyWork.lean) | `Gaussian.Exact.RAM.Double.inverse_work` | Total inverse via doubled real dimension, 384n³+204n²+46n+46. |
| [GridWork](../Discrepancy/GridWork.lean) | `Gaussian.Exact.RAM.Interpolation.coefficients_work` | Characteristic polynomial from raw entries in O(n⁴+1). |
| [TaylorWork](../Discrepancy/TaylorWork.lean) | `Gaussian.Exact.RAM.Translate.decides`, `Gaussian.Exact.RAM.Translate.psd_work` | PSD decision on Hermitian input using the polynomial and quadratic translation. [Checks](../Discrepancy/TaylorChecks.lean). |
| [ScaleWork](../Discrepancy/ScaleWork.lean) | `Gaussian.Exact.RAM.Dyadic.execute`, `Gaussian.Exact.RAM.Dyadic.approximates` | Dyadic search, O(1+n⁴+H(n²+1)+H²) at height H. Approximation requires nonzero PSD input. |

## Bit complexity

Use `BitComplexity`. The [comparison](../BitComplexity/README.md#comparing-the-two-tape-algorithms)
explains the two input formats. The bit budget for one encoding does not
include conversion from the other.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [IntegerDot](../BitComplexity/IntegerDot.lean) | `IntegerDot.Small`, `IntegerDot.partialSum`, `IntegerDot.fits` | Magnitudes < 2ᵇ. Signed partial sums fit 2b+⌈log₂(n+1)⌉+2 bits. |
| [Fraction](../BitComplexity/Fraction.lean) | `Fraction.Fits.div_bound`, `Fraction.growth_bits` | Unreduced division uses b+c bits for b- and c-bit operands. [Total division](../BitComplexity/Tests/Fractions.lean). |
| [TapeDot](../BitComplexity/TapeDot.lean) | `Bit.tapeDot` | Signed stream and six blank work tapes, ≤ 146(n+1)(b+⌈log₂(n+2)⌉)² ticks. |
| [SizeBound](../BitComplexity/SizeBound.lean) | `Wire.RAM.transfer`, `Wire.RAM.table_time` | Simulate a successful rational execution. The structural bound includes store lengths, wire sizes and execution length. [Wire examples](../BitComplexity/WireChecks.lean). |
| [DotTime](../BitComplexity/DotTime.lean) | `Wire.RAM.compiledDot`, `Wire.RAM.twoMachines` | Raw encoded vectors, time `dotTime n b` including lookup and halt. |

## Machine proofs

Use `RAMLib`. Follow [negation](../RAMLib/Algebraic/Negation.lean) for a
first proof and the [RAM guide](../RAMLib/README.md) for scratch, width,
sampler and register conventions.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Algebraic.Negation](../RAMLib/Algebraic/Negation.lean) | `Algebraic.Negation.program_spec`, `Algebraic.Negation.opposite_work` | Load, negate, store and halt. Four instructions. |
| [Algebraic.Routine](../RAMLib/Algebraic/Routine.lean) | `Routine.andThen`, `Routine.via`, `Routine.run`, `Routine.work` | For compatible representations, add costs on successive values. Charge adapters separately. One final halt. |
| [GenericRAM.Loop](../RAMLib/GenericRAM/Loop.lean) | `Realizes.loop`, `Realizes.foldRange` | Supply invariant and step contract. Charge actual step prices, tests and back jumps. |
| [GenericRAM.Recursion](../RAMLib/GenericRAM/Recursion.lean) | `Realizes.tailRec` | Strict rank decrease, block budget sums step+2 then adds 2 for exit. |
| [Algebraic.IntegerSearch](../RAMLib/Algebraic/IntegerSearch.lean) | `Algebraic.IntegerSearch.ceil_spec`, `Algebraic.IntegerSearch.sqrt_spec` | Natural ceiling or integer square root of a natural input. Exact block costs `ceilCost` and `sqrtCost` logarithmic in the result plus two. |
| [Algebraic.DenominatorWork](../RAMLib/Algebraic/DenominatorWork.lean) | `Algebraic.Denominator.work` | Reduced denominator from one rational cell. O((b+1)²) for b=⌈log₂ max(⌈abs(x)⌉,den(x))⌉. |
| [SharedTape](../RAMLib/SharedTape.lean) | `Tape.supply`, `Tape.delivered` | Starting with zero register and length k at address zero, produce k shared fair bits in 6k+7. |
| [Algebraic.SamplerLaw](../RAMLib/Algebraic/SamplerLaw.lean) | `Sampler.realization`, `Sampler.failure_bound`, `Sampler.expected_time` | Positive range and enough uniform bits for k attempts. Failure ≤ 2⁻ᵏ. Expected consumer budget ≤ 36+18·width(n). [Examples](../RAMLib/SamplerChecks.lean). |

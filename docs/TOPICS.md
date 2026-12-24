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

Use `Theory` or a subject import to work across topics without the machine models. The
[audit](../Audit.lean) checks this property for the full import closure.
Choose an individual module below for a smaller dependency tree.

| Import | Try with `#check` | Scope |
|---|---|---|
| [Foundations](../Foundations.lean) | `TailRec.amortized`, `Tape.mean_le_two` | Termination, amortization and finite tape laws |
| [Algorithms.Matrix.Theory](../Algorithms/Matrix/Theory.lean) | `COO.mul_apply`, `Freivalds.sound` | Products, elimination and verification |
| [Algorithms.Solvers.Theory](../Algorithms/Solvers/Theory.lean) | `Richardson.convergence` | Iteration |
| [Algorithms.Graph.Theory](../Algorithms/Graph/Theory.lean) | `Graph.energy_eq`, `Cut.energy_eq_capacity` | Graphs and electrical responses |
| [Algorithms.Matrix.DotProduct.Theory](../Algorithms/Matrix/DotProduct/Theory.lean) | `IntegerDot.fits` | Signed arithmetic |
| [Applications.Discrepancy.Theory](../Applications/Discrepancy/Theory.lean) | `signing_operatorNorm`, `Algorithm.Input.round_correct` | Signing, directions and search counts |
| [Applications.Cut.Uniform.Theory](../Applications/Cut/Uniform/Theory.lean) | `RAM.Improve.correct`, `Work.measured` | Local search and conditional work estimates |
| [Applications.Cut.Nonuniform.Theory](../Applications/Cut/Nonuniform/Theory.lean) | `graph_integrality_gap`, `rounding_reduction` | Relaxation, embedding, SDP solution and rounding |

### Focused mathematics

Use the full import printed in the first column.

| Import | Try with `#check` | Statement and hypotheses |
|---|---|---|
| [Foundations.Probability.Uniform](../Foundations/Probability/Uniform.lean) | `Random.Batch.verify_uniform` | Track an invariant on the prefix of an independent uniform batch. |
| [Foundations.Arithmetic.PowerBound](../Foundations/Arithmetic/PowerBound.lean) | `PowerBound.subst`, `PowerBound.absorb` | Compose polynomial bounds and change the base. |
| [Foundations.Sequence.Chains](../Foundations/Sequence/Chains.lean) | `Sequence.Buckets.linked_group` | Build linked lists per key from a sequence of distinct records. |
| [Foundations.Sequence.Discovery](../Foundations/Sequence/Discovery.lean) | `Sequence.Search.Pending.prepend` | Compress pending depth-first search work by storing only list heads. |
| [Foundations.Sequence.Suborder](../Foundations/Sequence/Suborder.lean) | `Sequence.suborder_scan` | Enumerate a subset in the order of an input scan. |
| [Foundations.Sequence.Permutation](../Foundations/Sequence/Permutation.lean) | `Sequence.ofFn_permutation` | Identify a duplicate-free enumeration with a permutation of an indexed array. |
| [Foundations.Sequence.LastMatch](../Foundations/Sequence/LastMatch.lean) | `Sequence.lastMatch_eq`, `Sequence.lastMatch_congr` | Name each nonempty fibre by its last array index, independently of the encoding of the keys. |
| [Foundations.Sequence.BlockLabels](../Foundations/Sequence/BlockLabels.lean) | `Sequence.BlockLabels.Covers.join_eq` | Name blocks by leaf representatives and combine disjoint write lists. |
| [Foundations.Recursion.Worklist](../Foundations/Recursion/Worklist.lean) | `Worklist.finish`, `Worklist.total` | Prove emitted lists and cumulative costs for depth-first traversal with a pending stack. |
| [Foundations.Recursion.Pending](../Foundations/Recursion/Pending.lean) | `Worklist.stackInvariant`, `Worklist.pending` | Propagate properties to all frames still on the stack after any number of steps. |
| [Foundations.Sequence.Table](../Foundations/Sequence/Table.lean) | `Sequence.Rope.Indexed.locate`, `Sequence.Rope.fuse_spec`, `Sequence.Rope.chop_spec` | Indexed balanced paths, lazy weight shifts and parent-table writes for distinct payloads. |
| [Algorithms.Matrix.Vector.Theory](../Algorithms/Matrix/Vector/Theory.lean) | `Vector.inner`, `Vector.squaredDistance_eq`, `Vector.weightedSquares` | Finite sums on two real vectors of common length, including zero. |
| [Algorithms.Matrix.Dense.Theory](../Algorithms/Matrix/Dense/Theory.lean) | `Dense.mulVec_eq` | Rectangular product as a list of row dot products. |
| [Algorithms.Matrix.Sparse.Theory.Stream](../Algorithms/Matrix/Sparse/Theory/Stream.lean) | `COO.ofStream_entry`, `COO.ofStream_mul` | Restrict a list of triples to local coordinates, adding repeated entries. |
| [Algorithms.Matrix.Sparse.Theory.Support](../Algorithms/Matrix/Sparse/Theory/Support.lean) | `COO.ofSupport_mul` | Encode a rectangular operator from a finite superset of its nonzero entries. |
| [Algorithms.Matrix.Sparse.MulVec.Theory](../Algorithms/Matrix/Sparse/MulVec/Theory.lean) | `COO.mul_apply`, `COO.matrix_swap` | Sum stored contributions, or transpose by swapping row and column indices. |
| [Algorithms.Matrix.Sparse.ReadEntry](../Algorithms/Matrix/Sparse/ReadEntry.lean) | `COO.Arrays.read` | Read both indices and a weight from sparse coordinate arrays and advance the loop counter. |
| [Algorithms.Matrix.Sparse.Theory.Entries](../Algorithms/Matrix/Sparse/Theory/Entries.lean) | `COO.systemIn_mul`, `COO.systemIn_transpose` | Encode weighted set systems with any row numbering and one entry per membership. |
| [Algorithms.Matrix.Sparse.Theory.Select](../Algorithms/Matrix/Sparse/Theory/Select.lean) | `COO.system_spike` | Select one weighted set with a unit vector. |
| [Algorithms.Matrix.Sparse.Theory.Layered](../Algorithms/Matrix/Sparse/Theory/Layered.lean) | `COO.Layered.ofDisjoint`, `COO.Layered.charge_sum` | Represent disjoint rows at each level by owner indices. Endpoint charges add up to the separation indicator. |
| [Algorithms.Matrix.Sparse.Theory.OwnerScan](../Algorithms/Matrix/Sparse/Theory/OwnerScan.lean) | `COO.Layered.system_order`, `COO.Layered.scan_nodup`, `COO.Layered.scan_perm` | Enumerate every membership exactly once from level owners, skipping missing entries. |
| [Algorithms.Matrix.Order.Theory.Argmin](../Algorithms/Matrix/Order/Theory/Argmin.lean) | `Order.firstMin_le` | Select the first minimum in input order. |
| [Algorithms.Matrix.RowMajor.Array](../Algorithms/Matrix/RowMajor/Array.lean) | `Dense.flat_of_rows`, `Dense.rowAt` | Read one row or assemble a flat array from stored rows. The latter needs a width bound for the entire array. |
| [Algorithms.Matrix.RowMajor.Theory](../Algorithms/Matrix/RowMajor/Theory.lean) | `Dense.flat_apply`, `Dense.mul` | Row-major indexing and multiplication of compatible tables. |
| [Algorithms.Matrix.Order.Theory.Median](../Algorithms/Matrix/Order/Theory/Median.lean) | `Tournament.sorted_middle`, `Tournament.middle_pair_pair` | Read the upper median from a sorted permutation, including ties. |
| [Algorithms.Matrix.Elimination.Theory](../Algorithms/Matrix/Elimination/Theory.lean) | `Elimination.solution`, `Elimination.Batch.solves` | Total inverse convention. A unit determinant gives a solution for every column. |
| [Algorithms.Matrix.Elimination.Theory.GaussJordan](../Algorithms/Matrix/Elimination/Theory/GaussJordan.lean) | `Elimination.gaussJordan_eq`, `Elimination.nonsingular_iff` | Ordered-field elimination computes the total inverse and detects invertibility. |
| [Algorithms.Matrix.Elimination.Theory.Rank](../Algorithms/Matrix/Elimination/Theory/Rank.lean) | `row_gram_iff`, `Dense.gramFlag_eq_one` | The Gram determinant tests row independence over an ordered field. |
| [Algorithms.Solvers.Richardson.Theory](../Algorithms/Solvers/Richardson/Theory.lean) | `richardson`, `Richardson.convergence` | Given a solution and contraction factor ρ, the error is at most ρᵏ times the initial error. [Positive diagonal example](../Tests/Solvers/Convergence.lean). |
| [Algorithms.Matrix.Operator.Theory.Normal](../Algorithms/Matrix/Operator/Theory/Normal.lean) | `normal_apply` | Action of AᵀDA + μI for a rectangular A. |
| [Algorithms.Solvers.Chebyshev.Theory](../Algorithms/Solvers/Chebyshev/Theory.lean) | `Chebyshev.Spectrum.accuracy`, `Chebyshev.solveWith_queries` | Relative energy error, including singular systems. At most ⌈√(M/m) log(2/ε)/2⌉₊ calls to each operator suffice. |
| [Algorithms.Solvers.ConjugateGradient.Theory](../Algorithms/Solvers/ConjugateGradient/Theory.lean) | `ConjugateGradient.exact_of_rank`, `ConjugateGradient.accuracy` | Krylov optimality, exact termination by rank and comparison with the Chebyshev iterate. |
| [Algorithms.Matrix.JohnsonLindenstrauss.Theory](../Algorithms/Matrix/JohnsonLindenstrauss/Theory.lean) | `JL.simultaneous_le`, `JL.pairwise` | One sign table for a finite family of vectors or their pairwise distances. |
| [Algorithms.Matrix.Separation.Theory.Height](../Algorithms/Matrix/Separation/Theory/Height.lean) | `PSD.separate_eq_none`, `PSD.separate_negative`, `PSD.separate_small` | Symmetric input of any rank. Rational witnesses separate from the real PSD cone. |
| [Algorithms.Solvers.Ellipsoid.Theory.Complete](../Algorithms/Solvers/Ellipsoid/Theory/Complete.lean) | `Ellipsoid.solve_complete`, `Ellipsoid.solve_no_ball` | The retained ball lies inside the initial ball. A timeout can occur on a nonempty set. |
| [Algorithms.Solvers.Ellipsoid.Theory.Forward](../Algorithms/Solvers/Ellipsoid/Theory/Forward.lean) | `Ellipsoid.optimize_weak` | Compare against the contracted set under explicit error budgets. |
| [Algorithms.Solvers.Ellipsoid.Theory.Strong](../Algorithms/Solvers/Ellipsoid/Theory/Strong.lean) | `Ellipsoid.optimize_strong`, `Ellipsoid.optimize_spread` | Exact membership with additive objective error for a well-bounded convex body. |
| [Algorithms.Solvers.Ellipsoid.Theory.Reverse](../Algorithms/Solvers/Ellipsoid/Theory/Reverse.lean) | `Ellipsoid.separate_sixth` | Convert ε/6 optimization to ε separation without an interior promise. |
| [Algorithms.Solvers.SDP.Theory.Find](../Algorithms/Solvers/SDP/Theory/Find.lean) | `SDP.System.find_complete`, `SDP.System.find_sound` | Exact feasibility from a bounded witness with positive margin. |
| [Algorithms.Solvers.SDP.Theory.JointSpec](../Algorithms/Solvers/SDP/Theory/JointSpec.lean) | `SDP.Joint.sound`, `SDP.Pencil.exists_certificate_zero` | Box-constrained penalized problem with a trace cap. |
| [Algorithms.Solvers.ProjectedGradient.Theory](../Algorithms/Solvers/ProjectedGradient/Theory.lean) | `Box.Curvature`, `Box.accuracy` | Feasible start, positive smoothness bound and tolerance. Compare the final objective with every feasible point. |
| [Algorithms.Solvers.Factorization.Theory](../Algorithms/Solvers/Factorization/Theory.lean) | `SparseFactor.run`, `SparseFactor.Good` | Ordered edits and the factor quality predicate used for error estimates. |
| [Algorithms.Matrix.Freivalds.Theory](../Algorithms/Matrix/Freivalds/Theory.lean) | `Freivalds.complete`, `Freivalds.sound`, `Freivalds.mean_rounds` | Exact acceptance, one-sided error and mean trial count on a uniform bit tape. |
| [Algorithms.Graph.Basic.Theory](../Algorithms/Graph/Basic/Theory.lean) | `Graph.lap_apply`, `Graph.energy_eq` | Nonnegative edge weights. Loops, parallel edges and isolates are allowed. |
| [Algorithms.Graph.Basic.Theory.Parallel](../Algorithms/Graph/Basic/Theory/Parallel.lean) | `Graph.NoParallelEdges`, `Graph.NoParallelEdges.edge_count_le` | Count distinct unordered endpoint pairs in loop-free graphs. |
| [Algorithms.Graph.Cut.Theory](../Algorithms/Graph/Cut/Theory.lean) | `Cut.energy_eq_capacity`, `Cut.balance_pos` | Boundary weight from an indicator and the criterion for positive balance. |
| [Algorithms.Graph.Energy.Theory](../Algorithms/Graph/Energy/Theory.lean) | `energy`, `EnergyInput.complete`, `Cut.membership` | The full sum of weighted squared edge differences equals the quadratic form. Use the indicator vector for a cut. |
| [Applications.Cut.Uniform.LocalSearch.Theory.Minimum](../Applications/Cut/Uniform/LocalSearch/Theory/Minimum.lean) | `RAM.Improve.correct` | For a valid starting cut, no valid single flip improves the final score. |
| [Applications.Cut.Nonuniform.Relaxation.Theory.Graph](../Applications/Cut/Nonuniform/Relaxation/Theory/Graph.lean) | `graph_integrality_gap` | Edge-list version of the nonuniform cut gap, with positive demand as in the theorem. |
| [Applications.Discrepancy.Signing.Theory.Existence](../Applications/Discrepancy/Signing/Theory/Existence.lean) | `signing_operatorNorm` | Hermitian family of rank ≤ r, r ≥ 1, starting point in the cube. [Zero start](../Tests/Discrepancy/Signing.lean). |

## Vectors and order statistics

Open `MatrixAlgorithms`. Start with the [reduction client](../Tests/Matrix/Vector/Reduction.lean).
For a certified scalar expression `e` of price b, `e.sum_call` reads live
vectors at arbitrary bases in ≤ (b+8)n+4 steps. `e.sum_time` adds setup and
output. `e.sum_run` includes halt and `e.sum_work` exports the linear bound.

| Module | Try with `#check` | Operation and cost |
|---|---|---|
| [Algorithms.Matrix.Vector.Reduction](../Algorithms/Matrix/Vector/Reduction.lean) | `Scalar.sum_call`, `Scalar.sum_run`, `Scalar.sum_work`, `Vector.product`, `Vector.differenceSquared`, `Vector.weightedSquare` | Sum a binary expression in (b+8)n+11. Dot product 9n+11. Squared distance or weighted squares 10n+11. |
| [Algorithms.Matrix.Vector.Arithmetic](../Algorithms/Matrix/Vector/Arithmetic.lean) | `Vector.add_work`, `Vector.diagonal_work`, `Vector.scale_work` | Overwrite the first vector. Addition and diagonal multiplication 10n+9, scalar multiplication 8n+9. [Empty inputs](../Tests/Matrix/Vector/Arithmetic.lean). |
| [Algorithms.Matrix.Vector.AffineRows](../Algorithms/Matrix/Vector/AffineRows.lean) | `Kernel.WeightedAffine.rows_spec` | Evaluate weighted affine forms on three columns in 16n + 7 instructions per output row. The input columns can overlap each other. |
| [Algorithms.Matrix.Vector.AdjacentRows](../Algorithms/Matrix/Vector/AdjacentRows.lean) | `Kernel.RowCursor.addNext`, `Kernel.RowCursor.scaleRow` | Update adjacent rows in place and advance the cursor by one row. |
| [Algorithms.Matrix.Vector.LowerBound](../Algorithms/Matrix/Vector/LowerBound.lean) | `Vector.dot_not_free`, `Vector.add_not_free` | No block can realize either operation for all encoded pairs in zero steps, even before halt. |
| [Algorithms.Matrix.Vector.Composition](../Algorithms/Matrix/Vector/Composition.lean) | `Vector.add_exact`, `Vector.twice_work`, `Vector.square_work`, `Vector.squared_work` | Addition exactly 10n+9. Compute x+2y in 20n+12, ‖x‖² in 7n+9, ‖x+y‖² in 17n+14. [Examples](../Tests/Matrix/Vector/Arithmetic.lean). |
| [Algorithms.Matrix.Vector.Pointwise](../Algorithms/Matrix/Vector/Pointwise.lean) | `Vector.zip_step`, `Vector.zip_work`, `Vector.div_work` | Paired update (b+9)n+9. Subtraction costs one scalar instruction, min/max two, total division four. [Zero divisor](../Tests/Matrix/Vector/Pointwise.lean). |
| [Algorithms.Matrix.Vector.Reciprocal](../Algorithms/Matrix/Vector/Reciprocal.lean) | `Vector.reciprocal_work` | Total reciprocals in place, 12n+7. Zero maps to zero. |
| [Algorithms.Matrix.Vector.Normalize](../Algorithms/Matrix/Vector/Normalize.lean) | `Vector.normalize_spec` | Divide by the sum with total division. Live block 14n+15. |
| [Algorithms.Matrix.Vector.StoredPair](../Algorithms/Matrix/Vector/StoredPair.lean) | `Pipeline.mapSum`, `Pipeline.time`, `Pipeline.fusion`, `Pipeline.reload_time` | Map then reduce with prices b,c in (b+c+17)n+14. Fusion saves 9n+3 in the budget. [Worked proof](../Tests/Matrix/Tutorial.lean). |
| [Algorithms.Matrix.Vector.Broadcast](../Algorithms/Matrix/Vector/Broadcast.lean) | `Scalar.broadcast_spec` | Apply a certified scalar expression with a fixed right operand in (8 + cost)n + 3 instructions, including in-place updates. |
| [Algorithms.Matrix.Vector.Total](../Algorithms/Matrix/Vector/Total.lean) | `Vector.total_work` | Sum a list, 6n+9. |
| [Algorithms.Matrix.Vector.Fold](../Algorithms/Matrix/Vector/Fold.lean) | `Vector.fold_work` | Left fold from zero, (b+5)n+9 for a certified binary block fitting the label bound. |
| [Algorithms.Matrix.Vector.Extrema](../Algorithms/Matrix/Vector/Extrema.lean) | `Extrema.minimum_work`, `Extrema.maximum_work` | Nonempty input, 7n+2. |
| [Algorithms.Matrix.Vector.Nonzero](../Algorithms/Matrix/Vector/Nonzero.lean) | `Kernel.chooseNonzero_spec`, `Kernel.unitScale_spec` | Find the least nonzero entry and rescale a vector in place. |
| [Algorithms.Matrix.Order.Theory.Packed](../Algorithms/Matrix/Order/Theory/Packed.lean) | `COO.quantile_pack` | Compact an active set without changing its weighted order statistic. |
| [Algorithms.Matrix.Order.Theory.Weighted](../Algorithms/Matrix/Order/Theory/Weighted.lean) | `Order.quantile_spec` | Weighted quantile with comparison and scan counts. [Ties and zero weights](../Tests/Matrix/Scan.lean). |
| [Algorithms.Matrix.Order.Theory.Fractional](../Algorithms/Matrix/Order/Theory/Fractional.lean) | `Order.allocate_spec` | Fractional knapsack with a common fraction for ties. |
| [Algorithms.Matrix.Order.Theory.Prefix](../Algorithms/Matrix/Order/Theory/Prefix.lean) | `Order.negativePrefix_spec` | Find a strict upper level set with negative signed mass by a single scan. |
| [Algorithms.Matrix.Order.Theory.Cutoff](../Algorithms/Matrix/Order/Theory/Cutoff.lean) | `Order.cutoff_equiv` | Recover a negative prefix from its threshold under any enumeration sorted by decreasing key. |
| [Algorithms.Matrix.Indexed.Stream](../Algorithms/Matrix/Indexed/Stream.lean) | `Indexed.stream_run`, `Indexed.stream_cost_le` | Weighted scatter from a list with repeated keys to a specified set of local labels in 4n+11m+18 instructions for m retained records. |
| [Algorithms.Matrix.Indexed.SelectPack](../Algorithms/Matrix/Indexed/SelectPack.lean) | `Indexed.Select.packMany_spec` | Apply one nonzero mask to several columns and compute their length headers. |
| [Algorithms.Matrix.Indexed.Inflate](../Algorithms/Matrix/Indexed/Inflate.lean) | `Indexed.Select.inflate_spec` | Restore a compact field column in mask order, inserting zero at each unselected position. |
| [Algorithms.Matrix.Sparse.Compress](../Algorithms/Matrix/Sparse/Compress.lean) | `COO.compress_spec`, `COO.compress_matrix` | Remove explicit zeros and return original indices in ≤ 44z + 36 instructions given resident arrays. |
| [Algorithms.Matrix.Indexed.Compact](../Algorithms/Matrix/Indexed/Compact.lean) | `Indexed.compact_run` | Weighted scatter on m records into n used labels in 4n+11m+18 instructions with encoded inputs. |
| [Algorithms.Matrix.Indexed.GatherScatter](../Algorithms/Matrix/Indexed/GatherScatter.lean) | `Indexed.gather_work`, `Indexed.scatter_work` | m valid indices. Gather in 9m+10, add into an existing vector in 11m+12. [Repeated indices](../Tests/Matrix/Vector/Indexed.lean). |
| [Algorithms.Matrix.Indexed.GatherZip](../Algorithms/Matrix/Indexed/GatherZip.lean) | `Kernel.gatherZip_spec` | Combine a gathered vector with another column using a certified scalar program and a single output buffer. |
| [Algorithms.Matrix.Indexed.GroupSum](../Algorithms/Matrix/Indexed/GroupSum.lean) | `Kernel.groupSum_spec` | Sum each group and return its total to every member in 20m + 4n + 13 instructions for m values and n possible keys. |
| [Algorithms.Matrix.Indexed.Group](../Algorithms/Matrix/Indexed/Group.lean) | `Kernel.markLast_spec`, `Kernel.groupBy_spec` | Group positions by a computed address with two scans and no table initialization. |
| [Algorithms.Matrix.Indexed.GroupPairs](../Algorithms/Matrix/Indexed/GroupPairs.lean) | `Kernel.groupPairs_spec` | Refine two label arrays in 24n + 6 steps. Either input can hold the result. |
| [Algorithms.Matrix.Indexed.GroupLabels](../Algorithms/Matrix/Indexed/GroupLabels.lean) | `Kernel.groupLabels_spec` | Group selected rows by a global label array in 20m + 6 steps. Scratch writes only touch selected labels. |
| [Algorithms.Matrix.Indexed.RestrictScan](../Algorithms/Matrix/Indexed/RestrictScan.lean) | `Indexed.Levels.restrictScan_spec` | Restrict a stack of global partitions to selected rows with a fixed number of extra singleton labels. |
| [Algorithms.Matrix.Indexed.LevelScan](../Algorithms/Matrix/Indexed/LevelScan.lean) | `Indexed.Levels.table_spec`, `Indexed.Levels.scan_spec` | Convert local label arrays to global owner indices with one blank level for a later query. |
| [Algorithms.Matrix.Indexed.Identity](../Algorithms/Matrix/Indexed/Identity.lean) | `Indexed.Levels.identity_spec`, `Indexed.Levels.words_at` | Write an identity permutation and relate packed partition rows to indexed reads. |
| [Algorithms.Matrix.Indexed.FillWord](../Algorithms/Matrix/Indexed/FillWord.lean) | `Kernel.fillWord_spec` | Fill a word array from a register with a bound on all store addresses. |
| [Algorithms.Matrix.Indexed.GroupStream](../Algorithms/Matrix/Indexed/GroupStream.lean) | `Indexed.GroupStream.emitAll_spec` | Produce index and representative pairs for length-prefixed groups. |
| [Algorithms.Matrix.Indexed.PackGroup](../Algorithms/Matrix/Indexed/PackGroup.lean) | `Indexed.GroupStream.appendGroup_spec` | Append a nonempty group with its length prefix and skip empty groups. |
| [Algorithms.Matrix.Indexed.Stable](../Algorithms/Matrix/Indexed/Stable.lean) | `Indexed.Stable.split_spec` | Split indices by a sparse field mask without changing the order within either child. |
| [Algorithms.Matrix.Indexed.BitGather](../Algorithms/Matrix/Indexed/BitGather.lean) | `Indexed.BitGather.gather_spec` | Read a bit at each listed key and write the corresponding field constant in list order. |
| [Algorithms.Matrix.Indexed.ScaledScatter](../Algorithms/Matrix/Indexed/ScaledScatter.lean) | `Indexed.scaledScatter_work` | Rescale a stream of increments, then scatter into a fresh vector. |
| [Algorithms.Matrix.Indexed.WeightedScatter](../Algorithms/Matrix/Indexed/WeightedScatter.lean) | `Indexed.weighted_work` | Initialize n zeros before adding m contributions, 4n+11m+18. [Repeated keys](../Tests/Matrix/Vector/Indexed.lean). |
| [Algorithms.Matrix.Indexed.ScatterBuffer](../Algorithms/Matrix/Indexed/ScatterBuffer.lean) | `Kernel.scaleScatter_spec` | Rescale a resident vector in place and scatter it to a separate buffer with a read-only index array. |
| [Algorithms.Matrix.Order.Sort](../Algorithms/Matrix/Order/Sort.lean) | `Tournament.correct`, `Tournament.run`, `Tournament.work` | Sorted permutation and inverse, ties allowed. 24+59n+19n⌊log₂ n⌋. |
| [Algorithms.Matrix.Workspace.Template](../Algorithms/Matrix/Workspace/Template.lean) | `Workspace.Template.build_spec` | Generate records containing indices, constants and pointers with fixed stride. |
| [Algorithms.Matrix.Workspace.Interleave](../Algorithms/Matrix/Workspace/Interleave.lean) | `Workspace.interleave_spec`, `Workspace.copyWeights_spec` | Interleave coordinate arrays and extract a weight vector from the same page. |
| [Algorithms.Matrix.Workspace.Operator](../Algorithms/Matrix/Workspace/Operator.lean) | `Workspace.apply_spec` | Call a certified rectangular operator without moving the matrix or the input vector. |
| [Algorithms.Matrix.Workspace.Sparse](../Algorithms/Matrix/Workspace/Sparse.lean) | `Workspace.SparsePage.reordered`, `Workspace.SparsePage.forward`, `Workspace.SparsePage.adjoint` | Use either product on any resident coordinate array with the same matrix and entry count. |
| [Algorithms.Matrix.Workspace.Owners](../Algorithms/Matrix/Workspace/Owners.lean) | `Workspace.SparsePage.ofOwners`, `Workspace.coordinateCells_systemIn` | Read a sparse set system in owner order with a chosen row numbering. |
| [Algorithms.Matrix.Workspace.PairRows](../Algorithms/Matrix/Workspace/PairRows.lean) | `Workspace.pairRows_spec` | Expand pairs from a resident sparse pattern into a disjoint page. |
| [Algorithms.Matrix.Workspace.Pointwise](../Algorithms/Matrix/Workspace/Pointwise.lean) | `Workspace.zip_spec` | Run a parameterized binary operation with optional in-place updates. |
| [Algorithms.Matrix.Workspace.Counter](../Algorithms/Matrix/Workspace/Counter.lean) | `Workspace.counted_spec` | Repeat a block with an exact real counter and bound storage at every instruction. |
| [Algorithms.Matrix.Workspace.Transfers](../Algorithms/Matrix/Workspace/Transfers.lean) | `Workspace.transfer_spec` | Move balances between indexed entries and accumulate the weighted transfers in a second vector. |
| [Algorithms.Matrix.Workspace.Linear](../Algorithms/Matrix/Workspace/Linear.lean) | `Workspace.addScaled_spec` | Accumulate a scaled vector in a resident page. |
| [Algorithms.Matrix.Workspace.Argmin](../Algorithms/Matrix/Workspace/Argmin.lean) | `Workspace.minMask_spec` | Return a mask for the first minimum of a nonempty vector. |
| [Algorithms.Matrix.Workspace.Excess](../Algorithms/Matrix/Workspace/Excess.lean) | `Workspace.absOver_spec` | Measure the positive part of an absolute bound violation. |
| [Algorithms.Matrix.Workspace.Report](../Algorithms/Matrix/Workspace/Report.lean) | `Workspace.report_spec` | Export a scalar and two vectors with their lengths. |
| [Algorithms.Matrix.Workspace.Expanded](../Algorithms/Matrix/Workspace/Expanded.lean) | `Workspace.Expanded.report_spec` | Scale and scatter a resident flow into a report larger than a workspace page. |
| [Algorithms.Matrix.Workspace.Output](../Algorithms/Matrix/Workspace/Output.lean) | `Workspace.page_spec` | Give one output page to a kernel and preserve all other pages. |
| [Algorithms.Matrix.Workspace.Gather](../Algorithms/Matrix/Workspace/Gather.lean) | `Workspace.gather_spec`, `Workspace.setAt_spec`, `Workspace.setAt_packed` | Gather entries or write a word or field element at an indexed location. |
| [Algorithms.Matrix.Workspace.Payload](../Algorithms/Matrix/Workspace/Payload.lean) | `Workspace.zipTail_spec`, `Workspace.divideWeights_spec` | Update a packed record’s final vector, preserving the index arrays. |
| [Algorithms.Matrix.Workspace.Boundary](../Algorithms/Matrix/Workspace/Boundary.lean) | `Workspace.boundaries_spec`, `Workspace.freshBoundaries_spec` | Accumulate cut capacities from owner and edge pages in either order, optionally clearing the result page first. |
| [Algorithms.Matrix.Indexed.BoundaryProgram](../Algorithms/Matrix/Indexed/BoundaryProgram.lean) | `Indexed.Boundary.run`, `Indexed.Boundary.output_perm` | Share a single edge list across all levels and return the boundary totals through halt. |
| [Algorithms.Matrix.Indexed.SumRows](../Algorithms/Matrix/Indexed/SumRows.lean) | `Indexed.Boundary.Sources.sumRows` | Sum differing-owner weights along a vertex list, charging only the incidences visited. |
| [Algorithms.Matrix.Indexed.ChargeRows](../Algorithms/Matrix/Indexed/ChargeRows.lean) | `Indexed.Boundary.chargeRows_spec` | Write the boundary charge of every listed row using the same adjacency scan as the aggregate sum. |
| [Algorithms.Matrix.Indexed.SparseCopy](../Algorithms/Matrix/Indexed/SparseCopy.lean) | `Indexed.SparseCopy.write_spec` | Copy or reset only listed entries of a word column. |
| [Algorithms.Matrix.Indexed.ScatterRanks](../Algorithms/Matrix/Indexed/ScatterRanks.lean) | `Indexed.SparseCopy.ranks_spec` | Invert a stream of distinct keys into a sparse table of zero-based positions in 8n + 2 instructions. |
| [Algorithms.Matrix.Indexed.Restore](../Algorithms/Matrix/Indexed/Restore.lean) | `Indexed.SparseCopy.restored` | Restore a temporary sparse assignment while retaining changes outside the selected keys. |
| [Algorithms.Matrix.Indexed.ScatterPairs](../Algorithms/Matrix/Indexed/ScatterPairs.lean) | `Indexed.SparseCopy.fromValues_spec`, `Indexed.SparseCopy.fields_spec` | Scatter compact columns using a parallel key stream with optional per-entry conversion. |
| [Algorithms.Matrix.Indexed.ScatterFlags](../Algorithms/Matrix/Indexed/ScatterFlags.lean) | `Indexed.SparseCopy.labels_spec` | Translate compact flags to caller-supplied global labels and leave unlisted keys alone. |
| [Algorithms.Matrix.Indexed.MaskedCopy](../Algorithms/Matrix/Indexed/MaskedCopy.lean) | `Indexed.SparseCopy.fromValuesAt_spec`, `Indexed.SparseCopy.maskedCopy_spec` | Look up each selected key in a source column and write a sentinel for other listed keys. |
| [Algorithms.Matrix.Indexed.OwnerStream](../Algorithms/Matrix/Indexed/OwnerStream.lean) | `Indexed.Owner.stream_spec` | Emit row indices, column indices or unit weights across all levels of an owner table. |
| [Algorithms.Matrix.Indexed.OwnerTable](../Algorithms/Matrix/Indexed/OwnerTable.lean) | `Indexed.Owner.table_spec` | Write all three length-prefixed membership arrays from owner labels and the total entry count. |
| [Algorithms.Matrix.Indexed.PairTable](../Algorithms/Matrix/Indexed/PairTable.lean) | `Indexed.PairRows.Output.spec` | Expand a sparse pattern into adjacent signed rows or their matching cost keys, skipping row zero. |
| [Algorithms.Matrix.Workspace.Sweep](../Algorithms/Matrix/Workspace/Sweep.lean) | `Workspace.sweep_spec` | Sort, scan signed masses by level and reuse scratch for the output mask. |
| [Algorithms.Matrix.Workspace.LocatePage](../Algorithms/Matrix/Workspace/LocatePage.lean) | `Workspace.Segment.locate_spec` | Locate a page from the segment base and stride in five instructions after the solver returns. |
| [Algorithms.Matrix.Workspace.Allocate](../Algorithms/Matrix/Workspace/Allocate.lean) | `Workspace.allocate_spec` | Fractional allocation with a common fraction for all ties. |
| [Algorithms.Matrix.Workspace.BlockInput](../Algorithms/Matrix/Workspace/BlockInput.lean) | `Workspace.block_input`, `Workspace.encode_set` | Use one contiguous slice across several pages. |
| [Algorithms.Matrix.Workspace.Return](../Algorithms/Matrix/Workspace/Return.lean) | `Workspace.loaded_program`, `Workspace.loaded_with_tail`, `Workspace.wrap_spec` | Load a register header and stored pages, then return an encoded slice with time and memory bounds. |
| [Algorithms.Matrix.Indexed.MarkCompact](../Algorithms/Matrix/Indexed/MarkCompact.lean) | `Indexed.Mark.fold_at` | Reuse a scratch vector for successive weighted group tests and return all marked indices in one mask. |
| [Algorithms.Matrix.Indexed.MarkPass](../Algorithms/Matrix/Indexed/MarkPass.lean) | `Indexed.Mark.accumulate_spec` | Accumulate weighted totals into fresh storage and update flags in place, with independent input and output addresses. |
| [Algorithms.Matrix.Indexed.MarkSelected](../Algorithms/Matrix/Indexed/MarkSelected.lean) | `Indexed.Mark.testSelected_spec` | Test a selection of m rows from global labels and capacities in 60m + 32 instructions, independent of the global row count. |
| [Algorithms.Matrix.Indexed.SelectedScan](../Algorithms/Matrix/Indexed/SelectedScan.lean) | `Indexed.Mark.scanSelected_spec` | Scan synchronized label and capacity tables with a single reusable selection and scratch buffer. |
| [Algorithms.Matrix.Indexed.MarkEquiv](../Algorithms/Matrix/Indexed/MarkEquiv.lean) | `Indexed.Mark.fold_equiv`, `Indexed.Mark.grouped_equiv` | Transport group tests across a row permutation and a relabeling of the occupied keys. |
| [Algorithms.Matrix.Order.WeightedSplit](../Algorithms/Matrix/Order/WeightedSplit.lean) | `Tournament.split_program`, `Tournament.splitAt_spec` | Select a strict side of a weighted median on the RAM. The in-place form preserves the keys and the gap between the two arrays. |
| [Algorithms.Matrix.Order.MaskedSplit](../Algorithms/Matrix/Order/MaskedSplit.lean) | `Tournament.maskedSplit_spec` | Select only active rows using a scratch copy of the masked weights and original keys. All three inputs survive the call. |
| [Algorithms.Matrix.Order.SplitOrder](../Algorithms/Matrix/Order/SplitOrder.lean) | `Tournament.splitMask_reindex` | Transport the weighted split along a permutation without assumptions on ties. |
| [Algorithms.Matrix.Order.Theory.Padding](../Algorithms/Matrix/Order/Theory/Padding.lean) | `Order.quantile_padding` | Pad a weighted quantile with arbitrary zero-weight keys. |
| [Algorithms.Matrix.Order.Quantile](../Algorithms/Matrix/Order/Quantile.lean) | `Tournament.weighted_spec` | Weighted order statistics on two vectors with a positive target. |
| [Algorithms.Matrix.Order.MedianAt](../Algorithms/Matrix/Order/MedianAt.lean) | `Tournament.rowsAt_spec` | Take all row medians in a resident table. |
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
| [Algorithms.Matrix.Sparse.Theory.Reindex](../Algorithms/Matrix/Sparse/Theory/Reindex.lean) | `COO.reindex_mul`, `COO.reindex_fold` | Transport sparse products and chains across a change of numbering without changing the stored entry count. |
| [Algorithms.Matrix.Sparse.Chain](../Algorithms/Matrix/Sparse/Chain.lean) | `COO.Chain.run_spec`, `COO.Chain.cells_length_le` | Apply a variable-length sequence of square matrices in place using one scratch vector. |
| [Algorithms.Matrix.Sparse.Diffusion.Write](../Algorithms/Matrix/Sparse/Diffusion/Write.lean) | `COO.Diffusion.write_spec` | Emit a symmetric stream normalized by row masses with diagonal residuals and checked division. |
| [Algorithms.Matrix.Sparse.Diffusion.Run](../Algorithms/Matrix/Sparse/Diffusion/Run.lean) | `COO.Diffusion.run_spec` | Build the complete record in 40n + 94z + 97 instructions for n vertices and z entries. |
| [Algorithms.Matrix.Sparse.NumberedStream](../Algorithms/Matrix/Sparse/NumberedStream.lean) | `COO.ofStream_numbered`, `COO.ofStream_perm` | Encode sparse entries using caller-supplied row and column numbers and permit changes in entry order. |
| [Algorithms.Matrix.Sparse.FromRecords](../Algorithms/Matrix/Sparse/FromRecords.lean) | `COO.Stream.fromRecords_spec` | Convert z interleaved entries into three length-prefixed sparse arrays in 21z + 21 instructions. |
| [Algorithms.Matrix.Sparse.DecodeRecords](../Algorithms/Matrix/Sparse/DecodeRecords.lean) | `COO.Stream.decodeRecords_spec` | Decode strided endpoint addresses in 18z + 2 instructions, preserving order and repeated coordinates. |
| [Algorithms.Matrix.Sparse.FromAddresses](../Algorithms/Matrix/Sparse/FromAddresses.lean) | `COO.Stream.fromAddresses_spec` | Read a count and strided address pairs into three COO arrays in 39z + 34 instructions. |
| [Algorithms.Matrix.Sparse.EmitLive](../Algorithms/Matrix/Sparse/EmitLive.lean) | `COO.Stream.emitLive_spec` | Append only nonzero entries whose column is in range, using at most nine instructions. |
| [Algorithms.Matrix.Dense.MulVec](../Algorithms/Matrix/Dense/MulVec.lean) | `Dense.mulVec_eq`, `Dense.mulVec_call`, `Dense.mulVec_time`, `Dense.mulVec_run`, `Dense.mulVec_work` | x followed by length-prefixed rows. m(9n+11)+16. |
| [Algorithms.Matrix.Sparse.Transpose](../Algorithms/Matrix/Sparse/Transpose.lean) | `COO.transpose_work` | Copy a coordinate table in transposed order, 21z+49. Use `COO.swap` for a mathematical view. |
| [Algorithms.Matrix.RowMajor.Arithmetic](../Algorithms/Matrix/RowMajor/Arithmetic.lean) | `Dense.add_work`, `Dense.scale_work` | Flat tables, in-place sum 10mn+10 or scale 8mn+10. |
| [Algorithms.Matrix.RowMajor.Transfer](../Algorithms/Matrix/RowMajor/Transfer.lean) | `Dense.readRow_spec`, `Dense.writeColumn_spec` | Move a row or column selected at runtime. |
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
| [Algorithms.Matrix.Operator.Call](../Algorithms/Matrix/Operator/Call.lean) | `Operator.twoQueries` | Apply the same square operator twice. Keep both answers and pay for the copy between calls. |
| [Algorithms.Matrix.Operator.Family](../Algorithms/Matrix/Operator/Family.lean) | `Operator.Family.correct`, `Operator.unit`, `Operator.diagonal`, `Operator.rows`, `Operator.triples` | Stored leaves, m outputs. Block prices 7m+3, 10m+4, m(9n+11)+7 and 4m+16z+15 respectively. |
| [Algorithms.Matrix.Operator.Application](../Algorithms/Matrix/Operator/Application.lean) | `Operator.Application.result`, `Operator.Application.run`, `Operator.Application.work` | One stored leaf with price M, pre-encoded input. Block M+10, through halt M+11 with fitting labels. [Graph queries](../Tests/Graph/Edges.lean). |
| [Algorithms.Matrix.Operator.Service](../Algorithms/Matrix/Operator/Service.lean) | `Operator.Implements.query`, `Operator.Implements.query_writes`, `Operator.twoQueries` | Persistent storage. Live block adds 4 per query. To apply a square operator twice with a paid copy, add 7n+14 to the two prices. [Live neighbor](../Tests/Matrix/Operator/Service.lean). |
| [Algorithms.Matrix.Operator.Plans](../Algorithms/Matrix/Operator/Plans.lean) | `Operator.Family.plan`, `Operator.Plan.comp`, `Operator.Chain.of`, `Operator.Plan.action_comp`, `Operator.Plan.cost_comp`, `Operator.Plan.query_call`, `Operator.Plan.query_run`, `Operator.Plan.query_work` | Lift a leaf at zero extra query cost. Composition costs the sum of both prices plus 7m+60. Encoded call adds 13, through halt 14. |
| [Algorithms.Matrix.Operator.Adjoint](../Algorithms/Matrix/Operator/Adjoint.lean) | `Operator.adjoint_direct` | Apply a transpose to a vector from the forward table in 4m + 16z + 15 instructions for m output rows and z entries. |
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
| [Algorithms.Solvers.Richardson.Program](../Algorithms/Solvers/Richardson/Program.lean) | `Solver.diagonalProblem`, `Solver.correction`, `Solver.solve`, `Solver.solve_eq`, `Solver.convergence`, `Solver.solve_call`, `Solver.solve_run`, `Solver.solve_time`, `Solver.solve_work` | x ↦ x + ηB(b−Ax). For query bounds T,U, 23+k(T+U+21n+33). Use `Solver.envelope` for bounds only on the trajectory. |
| [Algorithms.Solvers.Preconditioning.Diagonal](../Algorithms/Solvers/Preconditioning/Diagonal.lean) | `Preconditioned.solve_run`, `Preconditioned.dense_bound`, `Preconditioned.sparse_bound` | Two leaves with explicit buffer reuse. For a diagonal preconditioner, 23+k(9n²+42n+34) dense or 23+k(35n+16z+42) COO. [Examples](../Tests/Solvers/Preconditioned.lean). |
| [Algorithms.Solvers.Richardson.Dense.Work](../Algorithms/Solvers/Richardson/Dense/Work.lean) | `Richardson.solve_run`, `Richardson.zero_steps`, `Richardson.solve_approx`, `Richardson.solve_work` | Dedicated dense identity correction, 22+k(9n²+39n+21). The big-O theorem takes a schedule. [Half steps](../Tests/Solvers/Dense.lean). |
| [Algorithms.Solvers.Richardson.NormalWork](../Algorithms/Solvers/Richardson/NormalWork.lean) | `Normal.action`, `Normal.solve_time`, `Normal.error` | Shifted COO normal system with diagonal preconditioner, 23+k(21m+67n+32z+282). [Repeated entries](../Tests/Solvers/Normal.lean). |
| [Algorithms.Solvers.Factorization.Work](../Algorithms/Solvers/Factorization/Work.lean) | `Preconditioned.factored_time`, `Preconditioned.factored_bound`, `Preconditioned.energy_run` | Supplied factor with q ordered edits, 23+k(45n+16z+34q+68). Energy estimate needs a symmetric matrix, good positive factor, zero start, unit rate and k=4p. [Example](../Tests/Solvers/Factor.lean). |
| [Algorithms.Solvers.Chebyshev.Accuracy](../Algorithms/Solvers/Chebyshev/Accuracy.lean) | `Chebyshev.RAM.Problem.solve_approx`, `Chebyshev.RAM.Problem.solve_uniform` | Uniform stopping by the normalized Chebyshev recurrence, with an energy estimate and peak space. |
| [Algorithms.Solvers.Chebyshev.Sparse](../Algorithms/Solvers/Chebyshev/Sparse.lean) | `Chebyshev.RAM.Problem.factored_run` | Coordinate matrix and supplied sparse factor. Includes the cost of both products and all vector work. |
| [Algorithms.Solvers.ConjugateGradient.Work](../Algorithms/Solvers/ConjugateGradient/Work.lean) | `ConjugateGradient.RAM.solve_correct` | One program for all iteration counts. Includes the initial operator application, guarded quotients and a peak bound. |
| [Algorithms.Solvers.ConjugateGradient.Sparse](../Algorithms/Solvers/ConjugateGradient/Sparse.lean) | `ConjugateGradient.RAM.sparse_exact` | Solve consistent symmetric positive semidefinite systems in n passes without spectral input. |
| [Algorithms.Matrix.Separation.Binary.Work](../Algorithms/Matrix/Separation/Binary/Work.lean) | `PSD.Binary.search_polyTime` | Binary time and space for a full Schur sweep. |
| [Algorithms.Solvers.Ellipsoid.Binary.Solve](../Algorithms/Solvers/Ellipsoid/Binary/Solve.lean) | `Ellipsoid.Binary.solve_iterations_polyTime`, `Ellipsoid.Binary.solve_entry_bits` | Uniform oracle transducer, unary dimension and radius exponent. |
| [Algorithms.Solvers.SDP.Binary.Oracle](../Algorithms/Solvers/SDP/Binary/Oracle.lean) | `SDP.Binary.encoded_oracle_polyTime` | Explicit list of affine matrix blocks. |
| [Algorithms.Solvers.Ellipsoid.Binary.Weak](../Algorithms/Solvers/Ellipsoid/Binary/Weak.lean) | `Ellipsoid.Binary.weakOptimize_uniform`, `Ellipsoid.Binary.weakSeparate_uniform` | Derive the oracle precision, schedule and query costs in either direction. |
| [Algorithms.Solvers.SDP.Theory.Solve](../Algorithms/Solvers/SDP/Theory/Solve.lean) | `SDP.Pencil.bounded_spec`, `SDP.Pencil.exactPoint_spec` | Positive box radius, additive tolerance and shift budget. Exact repair also needs a rational strict point. |
| [Algorithms.Solvers.SDP.Binary.Solve](../Algorithms/Solvers/SDP/Binary/Solve.lean) | `SDP.Binary.minimize_polyTime`, `SDP.Binary.exactPoint_polyTime` | Packed rational coefficients, primal point, slack and dual matrix. |
| [Algorithms.Solvers.SDP.Theory.Relative](../Algorithms/Solvers/SDP/Theory/Relative.lean) | `SDP.Equations.maximize_complete` | Inner ball relative to the supplied equations. |
| [Algorithms.Solvers.SDP.Binary.Relative](../Algorithms/Solvers/SDP/Binary/Relative.lean) | `SDP.Equations.Binary.encoded_maximize_polyTime` | Includes elimination, substitution and reconstruction. |
| [Applications.SDP.Theory.MaxCut](../Applications/SDP/Theory/MaxCut.lean) | `MaxCut.solve_spec`, `MaxCut.upper_certificate` | Ordered weights and diagonal-one PSD matrices. |
| [Applications.SDP.Theory.Theta](../Applications/SDP/Theory/Theta.lean) | `Theta.solve_spec`, `Theta.dominates` | Trace-one matrices with edge entries fixed to zero. |
| [Applications.SDP.Binary.Work](../Applications/SDP/Binary/Work.lean) | `GraphBinary.encoded_maxCut_polyTime`, `GraphBinary.encoded_theta_polyTime` | Includes computation of geometric bounds. |
| [Algorithms.Solvers.SDP.Binary.Inspect](../Algorithms/Solvers/SDP/Binary/Inspect.lean) | `SDP.Equations.Binary.minimize_checked`, `SDP.Equations.Binary.inspect_sound` | Allow bounded residuals with exact equations or certify infeasibility inside the box. |
| [Applications.SDP.Binary.Moments.Solve](../Applications/SDP/Binary/Moments/Solve.lean) | `Moments.Binary.encoded_solve_polyTime`, `Moments.Binary.level_solve_polyTime` | Explicit supports or fixed level Boolean moments. |
| [Applications.SDP.Binary.Uncertainty](../Applications/SDP/Binary/Uncertainty.lean) | `Uncertainty.Binary.encoded_solve_polyTime` | Rectangular matrix, positive weight and tolerance, implicit sign inequalities. |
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
| [Algorithms.Matrix.JohnsonLindenstrauss.Generated](../Algorithms/Matrix/JohnsonLindenstrauss/Generated.lean) | `JL.project_random` | Project one vector using kn fair bits. The table and vector survive. |
| [Algorithms.Matrix.JohnsonLindenstrauss.Batch](../Algorithms/Matrix/JohnsonLindenstrauss/Batch.lean) | `JL.Batch.project_all` | One call projects all points with a simultaneous squared distance guarantee. Includes both halts. |
| [Algorithms.Matrix.JohnsonLindenstrauss.Automatic](../Algorithms/Matrix/JohnsonLindenstrauss/Automatic.lean) | `JL.Batch.Automatic.project_all` | One program chooses the dimension from ε and δ and returns a table preserving all squared distances jointly. |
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
| [Algorithms.Laplacian.Resistance.Theory.Driver](../Algorithms/Laplacian/Resistance/Theory/Driver.lean) | `Graph.Resistance.estimate_all`, `Graph.Resistance.estimate_bits` | One sampled factor for all pairs. Bounded fair-bit law includes draw and scan overruns. |
| [Algorithms.Laplacian.Resistance.Random](../Algorithms/Laplacian/Resistance/Random.lean) | `Graph.Resistance.batch_guarantee` | Produce the table of signed incidence demands with paid fair bits. |
| [Algorithms.Laplacian.Resistance.Query](../Algorithms/Laplacian/Resistance/Query.lean) | `Graph.Resistance.query_run` | Read two columns of a supplied solution table and restore original units. |
| [Algorithms.Laplacian.Resistance.Scores](../Algorithms/Laplacian/Resistance/Scores.lean) | `Graph.Resistance.scores_run` | Read out each estimated edge leverage from a supplied table. |
| [Algorithms.Laplacian.Resistance.Automatic](../Algorithms/Laplacian/Resistance/Automatic.lean) | `Graph.Resistance.Request.Tolerances.verified` | One program for connected support with real tolerances. All pairs share a factor and a joint success event. |
| [Algorithms.Laplacian.Resistance.Peak](../Algorithms/Laplacian/Resistance/Peak.lean) | `Graph.Resistance.Request.Tolerances.peak` | Peak workspace independent of weight spread. Includes prefixes ending in failure. |
| [Algorithms.Laplacian.Resistance.Resident](../Algorithms/Laplacian/Resistance/Resident.lean) | `Graph.Resistance.Resident.run` | Read-only queries in 12r+20 steps for r rows, without fresh bits. |
| [Algorithms.Laplacian.Sparsification.Theory.Grid](../Algorithms/Laplacian/Sparsification/Theory/Grid.lean) | `Graph.Sparsification.sparsify_bits` | Finite law for connected graphs. Approximate roots, signed solves, bounded factor work and independent grid draws. |
| [Algorithms.Laplacian.Sparsification.Width](../Algorithms/Laplacian/Sparsification/Width.lean) | `Graph.Sparsification.Machine.verified` | One fair-bit program from a graph and two words through halt for connected positive support. Includes width, workspace and all sources. |
| [Algorithms.Laplacian.Sparsification.Automatic](../Algorithms/Laplacian/Sparsification/Automatic.lean) | `Graph.Sparsification.Machine.General.automatic` | Spectral sampling on arbitrary support from the graph, ε and δ. Includes the zero-bit bypass and a query bound at every clock. |
| [Algorithms.Laplacian.Sampling.Quantile.Random](../Algorithms/Laplacian/Sampling/Quantile/Random.lean) | `Quantile.Machine.sample_bits` | Read nonnegative scores with positive sum and return indices from independent b-bit tickets through halt. |
| [Algorithms.Laplacian.Solve.Accelerated.Packed](../Algorithms/Laplacian/Solve/Accelerated/Packed.lean) | `Elim.Accelerated.packed_run` | Run multiple Chebyshev solves using a single packed factor, with peak space. |
| [Algorithms.Laplacian.Schur.Theory.Chain](../Algorithms/Laplacian/Schur/Theory/Chain.lean) | `Schur.Chain.Valid.approximate` | Recursive preconditioning with a supplied chain and local spectral comparisons. Counts products and edits. |
| [Algorithms.Laplacian.Schur.Theory.Preparation](../Algorithms/Laplacian/Schur/Theory/Preparation.lean) | `Schur.Halving.Preparation.graph_approximate` | Construct a halving chain from a rational graph and solve. Counts preparation and queries separately. |
| [Algorithms.Laplacian.Schur.Machine.Solve](../Algorithms/Laplacian/Schur/Machine/Solve.lean) | `Schur.Machine.Request.solve`, `Schur.Machine.Request.uniform` | Fixed 33-register solver for dense networks with recursive preconditioning, singular energy guarantee, logarithmic width and quadratic peak space. |
| [Algorithms.Laplacian.Solve.Solver.Work](../Algorithms/Laplacian/Solve/Solver/Work.lean) | `Solver.refinement`, `Solver.work` | Supported graph and consistent right-hand side. Pay preparation, O(n+1) setup and k times a correction plus O(n+m+1). [Projection solver](../Algorithms/Laplacian/Solve/Solver/Projection.lean). |
| [Algorithms.Laplacian.Solve.Program](../Algorithms/Laplacian/Solve/Program.lean) | `Elim.Incidence.Machine.Exact.Built.query` | Use the retained factor and bound the query by the number of draws on this path. |
| [Algorithms.Laplacian.Solve.Smoothing.Work](../Algorithms/Laplacian/Solve/Smoothing/Work.lean) | `Smoothing.program_run`, `Smoothing.program_error`, `Smoothing.linear` | Graph smoothing from raw graph and signal, 15n+22m+49+k(19n+38m+30). [One step](../Tests/Laplacian/Smoothing.lean). |
| [Algorithms.Graph.Sweep.Work](../Algorithms/Graph/Sweep/Work.lean) | `Sweep.valid`, `Sweep.work`, `Sweep.scored_work` | Optimal threshold cut for a nonconstant signal, O(m+n log n). [Tie handling](../Tests/Graph/Sweep.lean). |
| [Algorithms.Laplacian.Schur.Coalesce.Work](../Algorithms/Laplacian/Schur/Coalesce/Work.lean) | `Coalesce.work` | Combine parallel edges in O(n²+m+1). [Example](../Tests/Laplacian/Coalesce.lean). |
| [Algorithms.Laplacian.Schur.Machine.Work](../Algorithms/Laplacian/Schur/Machine/Work.lean) | `Schur.Machine.solve_work` | Exact consistent network system under `Network`, including singular systems. O(n³+m+1) with `System.size`. |
| [Algorithms.Graph.Electrical.Probe.Work](../Algorithms/Graph/Electrical/Probe/Work.lean) | `Electrical.Probe.work` | Response table with q probes, O(n³+m+qn²+mq+q+1). |
| [Algorithms.Graph.Electrical.Power.Work](../Algorithms/Graph/Electrical/Power/Work.lean) | `Electrical.Power.execute`, `Electrical.Power.work` | Repeated electrical response with cap r, O(n³+m+r(n²+1)+1). [Example](../Tests/Graph/Power.lean). |
| [Algorithms.Laplacian.Factor.Storage.Step.Transition](../Algorithms/Laplacian/Factor/Storage/Step/Transition.lean) | `Elim.Incidence.Machine.StateWith.project`, `Elim.Incidence.Machine.StateWith.advance` | Keep the projected factor across sampling. Update the graph, pool and history after writing the new edges. |
| [Algorithms.Laplacian.Factor.Storage.Certified](../Algorithms/Laplacian/Factor/Storage/Certified.lean) | `Elim.Incidence.Machine.measured`, `Elim.Incidence.Machine.log_builder` | Positive shifts and supplied finite-law samples. Expected cost from `measured`, failure ≤ 1/k with enough copies and k positive. [Builder example](../Tests/Laplacian/Builder.lean). |
| [Algorithms.Graph.Incidence.Compress](../Algorithms/Graph/Incidence/Compress.lean) | `Edges.reduceGraph_work` | Return the vertex count, capacity unit, retained indices and three edge arrays. |
| [Algorithms.Graph.Incidence.Budget](../Algorithms/Graph/Incidence/Budget.lean) | `Edges.prepareGraph_work` | Compute the sampling parameter and compact input using the shared field logarithm. |
| [Algorithms.Graph.Incidence.Unit](../Algorithms/Graph/Incidence/Unit.lean) | `Edges.normalize_work` | Normalize weights while preserving edge numbers and the vertex count. |

### Congestion approximators and fair flows

The [proof guide](CONGESTION.md) covers the compiled program, probability bound and corrected trimming argument.

| Module | Try with `#check` | Guarantee |
|---|---|---|
| [Algorithms.Graph.MaxFlow.Fixed.Verified](../Algorithms/Graph/MaxFlow/Fixed/Verified.lean) | `Congestion.Network.MaxFlow.Fixed.verified` | One program for all graphs. Original-edge feasible flow and certifying cut with a joint failure bound. |
| [Algorithms.Graph.MaxFlow.Fixed.Complexity](../Algorithms/Graph/MaxFlow/Fixed/Complexity.lean) | `Congestion.Network.MaxFlow.Fixed.near_linear` | Time and bit bounds in graph size, tolerance and the spread of positive capacities. |
| [Algorithms.Graph.MaxFlow.Accelerated.Complexity](../Algorithms/Graph/MaxFlow/Accelerated/Complexity.lean) | `Congestion.Network.MaxFlow.BoxSimplex.Accelerated.near_linear` | Graph-only box-simplex program with linear inverse accuracy up to two logarithmic factors. Includes setup, final repair, output and halt. |
| [Algorithms.Graph.MaxFlow.Accelerated.Space](../Algorithms/Graph/MaxFlow/Accelerated/Space.lean) | `Congestion.Network.MaxFlow.BoxSimplex.Accelerated.peak_bound` | Peak changed cells through the deadline, including partial sampler requests. The independent cap is polynomial in graph size and capacity spread. |
| [Algorithms.Graph.MaxFlow.Theory.Bisection](../Algorithms/Graph/MaxFlow/Theory/Bisection.lean) | `Congestion.Network.MaxFlow.BoxSimplex.search_approx` | Conditional on an adaptive saddle-point oracle and verified congestion controls. |
| [Algorithms.Graph.MaxFlow.Theory.Simultaneous](../Algorithms/Graph/MaxFlow/Theory/Simultaneous.lean) | `Congestion.Network.MaxFlow.BoxSimplex.simultaneous` | Accelerated arithmetic solver with one hierarchy for all terminal pairs and tolerances. The RAM implementation is in progress. |
| [Algorithms.Graph.Queries.Run](../Algorithms/Graph/Queries/Run.lean) | `Congestion.Network.Queries.verified`, `Congestion.Network.Queries.meets`, `Congestion.Network.Queries.clock_bound`, `Congestion.Network.Queries.same_program` | Build once, convert the hierarchy and answer a mixed batch in one online program. [Worked example](../Examples/Queries.lean). |
| [Algorithms.Graph.Queries.Products](../Algorithms/Graph/Queries/Products.lean) | `Congestion.Network.Queries.forward_product`, `Congestion.Network.Queries.transpose_product`, `Congestion.Network.Queries.Served.more` | Read the products in physical order and reuse the operator on data in memory. |
| [Algorithms.Graph.FairFlow.ApproximatorRun](../Algorithms/Graph/FairFlow/ApproximatorRun.lean) | `Congestion.Network.approximator_risk`, `Congestion.Network.approximator_returns` | Bound failure on the actual online exit, including a timeout, fault or incorrect partition rows. [Batch routing](../Examples/Congestion.lean). |
| [Algorithms.Graph.FairFlow.Compress](../Algorithms/Graph/FairFlow/Compress.lean) | `Congestion.Network.compact_run` | Identify the stable output with the normalized graph in the induced order. |
| [Algorithms.Graph.FairFlow.Restore](../Algorithms/Graph/FairFlow/Restore.lean) | `Congestion.Network.restore_run` | Reinsert zeros in the original edge order and restore units in ≤ 4m + 19k + 31 instructions including halt. |
| [Algorithms.Graph.FairFlow.Budget](../Algorithms/Graph/FairFlow/Budget.lean) | `Congestion.Network.setup_run` | Recover the exact parameter of the sampled theorem from the original edge arrays. |
| [Algorithms.Graph.FairFlow.Units](../Algorithms/Graph/FairFlow/Units.lean) | `Congestion.Network.unit_run` | Relate the in-place scan to the normalized network, including zero capacities. |
| [Algorithms.Graph.Congestion.Theory.Graph](../Algorithms/Graph/Congestion/Theory/Graph.lean) | `Graph.congestion_approximator`, `Graph.network_cut`, `Graph.network_net` | Indexed graphs using the library cut capacity and transposed incidence matrix. |
| [Algorithms.Graph.Congestion.Theory.Reindex](../Algorithms/Graph/Congestion/Theory/Reindex.lean) | `Congestion.Network.reindex_fair`, `Congestion.Network.reindex_approximates`, `Congestion.Network.indexed_reindex` | Change edge order in a solver while preserving conservation, fairness and all-demand bounds. |
| [Algorithms.Graph.Congestion.Theory.MapVertices](../Algorithms/Graph/Congestion/Theory/MapVertices.lean) | `Congestion.Network.map_fair`, `Congestion.Network.map_routes` | Change vertex coordinates while preserving flow coordinates and routing guarantees. |
| [Algorithms.Graph.Congestion.Theory.Estimate](../Algorithms/Graph/Congestion/Theory/Estimate.lean) | `Congestion.Network.Input.approximator` | Randomized hierarchy, all-demand congestion, oracle prerequisites and conditional work. [Proof map](CONGESTION.md). |
| [Algorithms.Graph.Congestion.Theory.Representatives](../Algorithms/Graph/Congestion/Theory/Representatives.lean) | `Congestion.concreteLevels_same`, `Congestion.Network.Approximates.relabel` | Name each suffix block by an actual member without changing the all-demand guarantee. |
| [Algorithms.Graph.Congestion.Theory.Relabel](../Algorithms/Graph/Congestion/Theory/Relabel.lean) | `Congestion.Network.Step.relabel` | Transport boundary degrees, mixing and transfers when block names change. |
| [Algorithms.Graph.Congestion.Theory.LeafLabels](../Algorithms/Graph/Congestion/Theory/LeafLabels.lean) | `Congestion.Network.leafLabels_root` | Use one record per vertex to represent terminal regions on every tape. |
| [Algorithms.Graph.Congestion.Theory.Walk](../Algorithms/Graph/Congestion/Theory/Walk.lean) | `Congestion.Network.walk_result`, `Congestion.Network.walk_stack` | Traverse a level and bound both stack height and cumulative region sizes. |
| [Algorithms.Graph.Congestion.Theory.Adjacency](../Algorithms/Graph/Congestion/Theory/Adjacency.lean) | `Congestion.Network.Adjacency.root`, `Congestion.Network.Adjacency.count` | Identify each regional weight with a sum over the two endpoint incidences of each edge. |
| [Algorithms.Graph.Congestion.Theory.AppendixB](../Algorithms/Graph/Congestion/Theory/AppendixB.lean) | `Congestion.Network.Fair.original_bounds`, `Congestion.Network.Fair.original_mixing` | Original trimming guarantees and the [counterexamples](../Tests/Graph/Trimming.lean). |
| [Algorithms.Graph.Congestion.Theory.CompactOracle](../Algorithms/Graph/Congestion/Theory/CompactOracle.lean) | `Congestion.Network.Ready.compact_family` | A positive-capacity instance with distinct nonempty tests. |
| [Algorithms.Graph.Congestion.Theory.Reduction](../Algorithms/Graph/Congestion/Theory/Reduction.lean) | `Congestion.Network.Input.maximum_flow`, `Congestion.Network.finish_flow` | Conditional maximum-flow reduction and mathematical residual correction. [Client](../Tests/Graph/Congestion.lean). |
| [Algorithms.Graph.Congestion.Theory.StreamLayer](../Algorithms/Graph/Congestion/Theory/StreamLayer.lean) | `Congestion.Network.stream_product`, `Congestion.Network.Response.stream_operator` | Two mass scatters and a projection matrix from sparse matching transfers. |
| [Algorithms.Graph.Congestion.Theory.FastExtract](../Algorithms/Graph/Congestion/Theory/FastExtract.lean) | `Congestion.Network.fastExtract_spec`, `Congestion.Network.fast_splices` | Indexed matching extraction, sparse sends and amortized path splices for a feasible input flow. |
| [Algorithms.Graph.Congestion.Theory.Subtract](../Algorithms/Graph/Congestion/Theory/Subtract.lean) | `Congestion.Network.Forest.indexed_peel`, `Congestion.Network.Indexed.subtract`, `Congestion.Network.Indexed.link` | Maintain signed forest residuals with indexed path updates. |
| [Algorithms.Graph.DynamicForest.Theory.Clean](../Algorithms/Graph/DynamicForest/Theory/Clean.lean) | `DynamicForest.Accessed.adjust`, `DynamicForest.clean_path` | Weighted exposed paths, minima and removal of tied exhausted edges. |
| [Algorithms.Graph.Congestion.Theory.PathIndex](../Algorithms/Graph/Congestion/Theory/PathIndex.lean) | `Congestion.Network.indexed_queries` | Correct root answers and splice count for matching extraction events. |
| [Algorithms.Graph.DynamicForest.Theory.Replay](../Algorithms/Graph/DynamicForest/Theory/Replay.lean) | `DynamicForest.expose_spec`, `DynamicForest.Legal.execute_spec`, `DynamicForest.Legal.execute_bound` | Indexed preferred paths for root queries, links and cuts. |
| [Algorithms.Graph.DynamicForest.Theory.Events](../Algorithms/Graph/DynamicForest/Theory/Events.lean) | `DynamicForest.Legal.edits_le` | Amortized preferred-child changes under access, link and cut. |
| [Algorithms.Graph.Congestion.Theory.RunForest](../Algorithms/Graph/Congestion/Theory/RunForest.lean) | `Congestion.Network.runForest_spec` | Bottleneck extraction and a legal sequence of forest operations. [Signed path](../Tests/Graph/Forest.lean). |
| [Algorithms.Graph.FairFlow.Theory.Schedule](../Algorithms/Graph/FairFlow/Theory/Schedule.lean) | `Congestion.Network.Controls.fairAlgorithm` | Compute a fair cut and its witnessing flow from balanced-demand tests. |
| [Algorithms.Graph.FairFlow.Theory.Generate](../Algorithms/Graph/FairFlow/Theory/Generate.lean) | `Congestion.Network.Input.computed`, `Congestion.Network.Input.computed_flow` | A hierarchy with certified fair answers and a final approximate maximum flow. [Disconnected example](../Tests/Graph/FairFlow.lean). |
| [Algorithms.Graph.FairFlow.Theory.Normalize](../Algorithms/Graph/FairFlow/Theory/Normalize.lean) | `Congestion.Network.sampled_approximator` | Nonnegative real capacities including fractional weights and zero edges. |
| [Algorithms.Graph.FairFlow.Theory.Growth](../Algorithms/Graph/FairFlow/Theory/Growth.lean) | `Congestion.Network.scheduled_le` | Bound the fair solver price by 2⁵¹² b⁴⁶ for positive b. |
| [Algorithms.Graph.FairFlow.Theory.Restore](../Algorithms/Graph/FairFlow/Theory/Restore.lean) | `Congestion.Network.Fair.restore` | Restore a flow to its original capacity units and reinsert zero edges. |
| [Algorithms.Graph.FairFlow.Apply](../Algorithms/Graph/FairFlow/Apply.lean) | `Congestion.Network.sampled_evaluates` | Evaluate the sampled family and its transpose in the original units. |
| [Algorithms.Graph.FairFlow.Bits](../Algorithms/Graph/FairFlow/Bits.lean) | `Congestion.Network.sampled_bits`, `Congestion.Network.sign_read` | Generate the complete sign tape from fair queries, with explicit width, time and buffer addresses. |
| [Algorithms.Graph.FairFlow.SignCount](../Algorithms/Graph/FairFlow/SignCount.lean) | `Congestion.Network.prepareSigns_spec` | Read both graph sizes and the bit budget, then position the sign table immediately after the compact graph. |
| [Algorithms.Graph.FairFlow.Execution](../Algorithms/Graph/FairFlow/Execution.lean) | `Congestion.Network.sampled_execution` | One success event for the measured hierarchy, sparse evaluations and all flow requests. |
| [Algorithms.Graph.FairFlow.Online](../Algorithms/Graph/FairFlow/Online.lean) | `Congestion.Network.sampled_online` | Install all signs in live RAM with a deadline and a bound on workspace. |
| [Algorithms.Graph.FairFlow.Raw](../Algorithms/Graph/FairFlow/Raw.lean) | `Congestion.Network.sampled_input` | Run preparation and sampling from the raw input in one program. Retain the compact graph and all original indices of live edges. |
| [Algorithms.Graph.FairFlow.VisitMask](../Algorithms/Graph/FairFlow/VisitMask.lean) | `Congestion.Network.Traversal.LocalMask.fromTable` | Connect the stored random bits and the measured calls to a single local mask routine for all levels. |
| [Algorithms.Graph.FairFlow.RawHierarchy](../Algorithms/Graph/FairFlow/RawHierarchy.lean) | `Congestion.Network.RawOutput.hierarchy` | Resume a successful sampler run in 25 registers and preserve its approximation certificate through row generation. |
| [Algorithms.Graph.FairFlow.StoredApproximator](../Algorithms/Graph/FairFlow/StoredApproximator.lean) | `Congestion.Network.RawOutput.approximator`, `Congestion.Network.StoredApproximator.quality` | Refine generated rows in place and certify their simultaneous demand guarantee. |
| [Algorithms.Graph.FairFlow.OnlineApprox](../Algorithms/Graph/FairFlow/OnlineApprox.lean) | `Congestion.Network.online_approximator`, `Congestion.Network.ApproxOutput.withRows` | Run the full online program through halt with a verified regional mask subroutine. |
| [Algorithms.Graph.FairFlow.ApproxWidth](../Algorithms/Graph/FairFlow/ApproxWidth.lean) | `Congestion.Network.compile_approximator`, `Congestion.Network.loops_approximator` | Choose a width for all addresses and bound the deadline using the original graph size. No mask routine is required for loops alone. |
| [Algorithms.Graph.FairFlow.LocateDraw](../Algorithms/Graph/FairFlow/LocateDraw.lean) | `Congestion.Network.Traversal.Call.locate` | Locate the current draw and recover the number of stored partition rows in 20 instructions. |
| [Algorithms.Graph.FairFlow.PrepareMask](../Algorithms/Graph/FairFlow/PrepareMask.lean) | `Congestion.Network.Traversal.MaskFor.prepend`, `Congestion.Network.Traversal.LocalMask.of_located` | Compose a preparation block with a local mask routine and charge the lookup to the region. |
| [Algorithms.Graph.FairFlow.ReadRound](../Algorithms/Graph/FairFlow/ReadRound.lean) | `Congestion.Network.Traversal.Call.gather`, `Congestion.Network.Traversal.LocalMask.of_projected` | Read each round in regional order and supply the first projection to the local game. |
| [Algorithms.Graph.FairFlow.PlayGame](../Algorithms/Graph/FairFlow/PlayGame.lean) | `Congestion.Network.Traversal.RoundFrame.turn`, `Congestion.Network.Traversal.RoundFrame.play` | Run the matching loop with indexed draws and a verified update for each legal position. |
| [Algorithms.Graph.FairFlow.MatchRegion](../Algorithms/Graph/FairFlow/MatchRegion.lean) | `Congestion.Network.Traversal.LocalMask.of_rounds` | Compose the matching updates and trim with the hierarchy and account for all game overhead. |
| [Algorithms.Graph.FairFlow.ApplyLayers](../Algorithms/Graph/FairFlow/ApplyLayers.lean) | `Congestion.Network.Traversal.applyLayers` | Apply a stored projection history in physical region order while preserving the sparse matrices. |
| [Algorithms.Graph.FairFlow.ProjectionCall](../Algorithms/Graph/FairFlow/ProjectionCall.lean) | `Congestion.Network.Traversal.StoredLayers.replay` | Save the live registers, run the projection stack and restore the traversal for the next reply. |
| [Algorithms.Graph.FairFlow.PlayLayers](../Algorithms/Graph/FairFlow/PlayLayers.lean) | `Congestion.Network.Traversal.LocalMask.of_replies` | Initialize the active column and empty history, then supply the current projection to every matching reply. |
| [Algorithms.Graph.FairFlow.MassStep](../Algorithms/Graph/FairFlow/MassStep.lean) | `Congestion.Network.Traversal.RoundFrame.measureMass` | Compute the active mass from root weights in stable order, preserving the game history and the projection. |
| [Algorithms.Graph.FairFlow.CompileGame](../Algorithms/Graph/FairFlow/CompileGame.lean) | `Congestion.Network.compile_game`, `Congestion.Network.history_room` | Reserve the projection history and compile with only a live reply and a final trim. |
| [Algorithms.Graph.FairFlow.SelectSide](../Algorithms/Graph/FairFlow/SelectSide.lean) | `Congestion.Network.Traversal.RoundFrame.split` | Read the root weights and projection from the running game and produce the source side in regional vertex order. |
| [Algorithms.Graph.FairFlow.CompileSplit](../Algorithms/Graph/FairFlow/CompileSplit.lean) | `Congestion.Network.compile_split` | Include the active split, register saves and sorting workspace in the online hierarchy compiler. |
| [Algorithms.Graph.FairFlow.PrepareMatch](../Algorithms/Graph/FairFlow/PrepareMatch.lean) | `Congestion.Network.Traversal.MatchingReplies.prepend` | Compose verified preparation steps while retaining the round state and accumulating the per-region price. |
| [Algorithms.Graph.FairFlow.CompileSpokes](../Algorithms/Graph/FairFlow/CompileSpokes.lean) | `Congestion.Network.compile_spokes` | Build all three capacity columns in the split workspace before the matching call. |
| [Algorithms.Graph.FairFlow.StartTrim](../Algorithms/Graph/FairFlow/StartTrim.lean) | `Congestion.Network.Traversal.RoundFrame.supply` | Compute pruning supply from the final game mask and original incidence lists, reusing the retired projection history. |
| [Algorithms.Graph.FairFlow.CompileTrim](../Algorithms/Graph/FairFlow/CompileTrim.lean) | `Congestion.Network.compile_trim` | Compute internal trimming supply and expand compact regional membership flags into a global mask. |
| [Algorithms.Graph.FairFlow.PreparePrune](../Algorithms/Graph/FairFlow/PreparePrune.lean) | `Congestion.Network.Traversal.CompactTrims.preparePrune` | Build removed flags after the trimming supply and preserve the active flags for the next stage. |
| [Algorithms.Graph.FairFlow.PruneOrder](../Algorithms/Graph/FairFlow/PruneOrder.lean) | `Congestion.Network.Traversal.prune_rows` | Use computed suffix labels and regional row positions for all the pruning tests. |
| [Algorithms.Graph.FairFlow.PruneCall](../Algorithms/Graph/FairFlow/PruneCall.lean) | `Congestion.Network.Traversal.RoundFrame.prune` | Execute the pruning tests from shared labels and boundary capacities. Preserve both tables and all live traversal registers. |
| [Algorithms.Graph.FairFlow.PrepareLevel](../Algorithms/Graph/FairFlow/PrepareLevel.lean) | `Congestion.Network.Traversal.preparedHierarchy` | Run a shared preparation step once per hierarchy level, protecting its data across every regional call. |
| [Algorithms.Graph.FairFlow.BuildTables](../Algorithms/Graph/FairFlow/BuildTables.lean) | `Congestion.Network.Traversal.WeightInput.buildTables` | Copy and refine a hierarchy prefix and compute all block capacities from the existing adjacency directory. |
| [Algorithms.Graph.FairFlow.TableMask](../Algorithms/Graph/FairFlow/TableMask.lean) | `Congestion.Network.Traversal.TableMask.fromTable` | Build label and capacity tables once per level and preserve them across regional calls. |
| [Algorithms.Graph.FairFlow.PlayTables](../Algorithms/Graph/FairFlow/PlayTables.lean) | `Congestion.Network.Traversal.TableMask.of_replies`, `Congestion.Network.Traversal.CompactTrims.pruned` | Preserve shared pruning data across the game, compute supplies and scan all tests before the final fair cut. |
| [Algorithms.Graph.FairFlow.CompilePrune](../Algorithms/Graph/FairFlow/CompilePrune.lean) | `Congestion.Network.compile_prune`, `Congestion.Network.compile_using` | Compile the sampler, row builder and final refinement with per-level pruning included. |
| [Algorithms.Graph.FairFlow.Surviving](../Algorithms/Graph/FairFlow/Surviving.lean) | `Congestion.Network.Traversal.prepareSurvivors` | Recover the surviving vertices and recompute the trimming supply after pruning. |
| [Algorithms.Graph.FairFlow.ActiveWeight](../Algorithms/Graph/FairFlow/ActiveWeight.lean) | `Congestion.Network.Traversal.WeightInput.activeWeight` | Scan the root weights on the surviving subregion in the original regional order. |
| [Algorithms.Graph.FairFlow.CompileArcs](../Algorithms/Graph/FairFlow/CompileArcs.lean) | `Congestion.Network.compile_arcs` | Build all three terminal capacities for matching and trimming before each fair-cut call. |
| [Algorithms.Graph.FairFlow.CompileCuts](../Algorithms/Graph/FairFlow/CompileCuts.lean) | `Congestion.Network.compile_cuts` | Combine the computed source side with the pruned vertices to obtain the final regional mask. |
| [Algorithms.Graph.FairFlow.CompileTransfers](../Algorithms/Graph/FairFlow/CompileTransfers.lean) | `Congestion.Network.compile_transfers` | Compile the history update from a local transfer buffer, sparse writer and trimming cut. |
| [Algorithms.Graph.FairFlow.CompileShipments](../Algorithms/Graph/FairFlow/CompileShipments.lean) | `Congestion.Network.compile_shipments` | Apply the verified sparse writer to matching shipments and source-side flags. |
| [Algorithms.Graph.FairFlow.CompileRegional](../Algorithms/Graph/FairFlow/CompileRegional.lean) | `Congestion.Network.compile_regional` | Compile the full trimming path, leaving the matching cut and extracted shipments as one local routine. |
| [Algorithms.Graph.FairFlow.CompileMatching](../Algorithms/Graph/FairFlow/CompileMatching.lean) | `Congestion.Network.compile_matching` | Execute both regional solvers, leaving the conversion from flow to shipments as a parameter. |
| [Algorithms.Graph.FairFlow.CompileForest](../Algorithms/Graph/FairFlow/CompileForest.lean) | `Congestion.Network.compile_forest` | Share the initialized forest over all hierarchy levels and charge setup once. |
| [Algorithms.Graph.FairFlow.FinishForest](../Algorithms/Graph/FairFlow/FinishForest.lean) | `Congestion.Network.Regional.finishForest_spec` | Complete the sparse header, run extraction and convert shipments to local coordinates using the released journal. |
| [Algorithms.Graph.FairFlow.RunExtraction](../Algorithms/Graph/FairFlow/RunExtraction.lean) | `Congestion.Network.Traversal.runExtraction` | Extract local shipments from the computed flow while preserving the regional tables. |
| [Algorithms.Graph.FairFlow.VerifiedApproximator](../Algorithms/Graph/FairFlow/VerifiedApproximator.lean) | `Congestion.Network.verified_approximator` | Construct a congestion approximator from the original graph on the online algebraic RAM. |
| [Algorithms.Graph.FairFlow.ApproximatorShape](../Algorithms/Graph/FairFlow/ApproximatorShape.lean) | `Congestion.Network.same_approximator` | Use the same program, width and deadline for every input with the same three counts and bit parameter. |
| [Algorithms.Graph.FairFlow.ApproximatorCost](../Algorithms/Graph/FairFlow/ApproximatorCost.lean) | `Congestion.Network.approximator_time` | Bound the complete instruction deadline by a polynomial in b times the original graph size. |
| [Algorithms.Graph.FairFlow.UpdateStream](../Algorithms/Graph/FairFlow/UpdateStream.lean) | `Congestion.Network.Traversal.update_of_fair`, `Congestion.Network.Traversal.orderedLayer_advances` | Represent a matching update in traversal order and prove its effect on every future projection. |
| [Algorithms.Graph.FairFlow.ProduceLayer](../Algorithms/Graph/FairFlow/ProduceLayer.lean) | `Congestion.Network.Traversal.ProducesLayers.replies` | Append a single sparse update to the projection history and preserve all earlier records. |
| [Algorithms.Graph.FairFlow.GameCandidate](../Algorithms/Graph/FairFlow/GameCandidate.lean) | `Congestion.Network.Traversal.game_candidate` | Identify the surviving vertices and transfer stream from the validated matching candidate. |
| [Algorithms.Graph.FairFlow.NewLayer](../Algorithms/Graph/FairFlow/NewLayer.lean) | `Congestion.Network.Traversal.RoundFrame.newLayer` | Combine a local sparse writer with in-place mask and weight updates, preserving the history prefix. |
| [Algorithms.Graph.FairFlow.ZipColumn](../Algorithms/Graph/FairFlow/ZipColumn.lean) | `Congestion.Network.Traversal.zipColumn_spec` | Apply a certified scalar operation to two compact columns using equality on a region. |
| [Algorithms.Graph.FairFlow.Pages](../Algorithms/Graph/FairFlow/Pages.lean) | `Congestion.Network.RawOutput.pages`, `Congestion.Network.restoreCells_report`, `Congestion.Network.Certificate.solve` | Use the compacted edge order for the graph page, solver report and restoration scan. |
| [Algorithms.Graph.FairFlow.RestoredProgram](../Algorithms/Graph/FairFlow/RestoredProgram.lean) | `Congestion.Network.Balance.retarget`, `Congestion.Network.Balance.restored_program`, `Congestion.Network.Certificate.restored` | Solve and validate from compact inputs, then restore original flow units and edge slots before halt. |
| [Algorithms.Graph.FairFlow.Refined](../Algorithms/Graph/FairFlow/Refined.lean) | `Congestion.Network.Certificate.refined`, `Congestion.Network.Certificate.refined_answer` | Apply the concrete hierarchy and solve later flow requests on the same success event. |
| [Algorithms.Graph.FairFlow.LevelOrder](../Algorithms/Graph/FairFlow/LevelOrder.lean) | `Congestion.Network.LevelOrder.query_rows` | Identify consecutive level arrays with the solver query page. |
| [Algorithms.Graph.FairFlow.Theory.LocalFamilies](../Algorithms/Graph/FairFlow/Theory/LocalFamilies.lean) | `Congestion.Network.Controls.cover`, `Congestion.Network.Regional.controls` | Certify local labels by covering every required cut test, including singleton hubs. |
| [Algorithms.Graph.FairFlow.Theory.Coordinates](../Algorithms/Graph/FairFlow/Theory/Coordinates.lean) | `Congestion.Network.Controls.coordinates`, `Congestion.Network.Fair.decode` | Move a solver to the supplied vertex and edge orders and decode the returned cut and flow. |
| [Algorithms.Graph.FairFlow.RegionalSolver](../Algorithms/Graph/FairFlow/RegionalSolver.lean) | `Congestion.Network.Regional.answer` | Run and validate the regional solver with repeated partition rows in physical order. |
| [Algorithms.Graph.FairFlow.EmitOrdinary](../Algorithms/Graph/FairFlow/EmitOrdinary.lean) | `Congestion.Network.Regional.EdgeInput.ordinary` | Append live ordinary arcs by traversing the selected incidence lists in physical order. |
| [Algorithms.Graph.FairFlow.EmitArcs](../Algorithms/Graph/FairFlow/EmitArcs.lean) | `Congestion.Network.Regional.EdgeInput.arcs` | Stream ordinary edges and all three spoke columns in solver order for either matching or trimming. |
| [Algorithms.Graph.FairFlow.FromAdjacency](../Algorithms/Graph/FairFlow/FromAdjacency.lean) | `Congestion.Network.Regional.ArcInput.proposal` | Build, solve and validate a compact regional proposal using the hierarchy’s adjacency lists and shared test tables. |
| [Algorithms.Graph.FairFlow.ProposalBudget](../Algorithms/Graph/FairFlow/ProposalBudget.lean) | `Congestion.Network.Regional.proposal_price`, `Congestion.Network.Regional.proposal_space` | Bound proposal time by the current region’s incidence count and share one workspace across calls. |
| [Algorithms.Graph.FairFlow.SolveTrim](../Algorithms/Graph/FairFlow/SolveTrim.lean) | `Congestion.Network.Regional.TrimStart.solve` | Select survivors, run the compact solver and return cut flags in parent order. |
| [Algorithms.Graph.FairFlow.SolveMatch](../Algorithms/Graph/FairFlow/SolveMatch.lean) | `Congestion.Network.Regional.ProposalStart.matching` | Return the matching cut in the projection column and retain the edge-ordered flow. |
| [Algorithms.Graph.FairFlow.ForestRecords](../Algorithms/Graph/FairFlow/ForestRecords.lean) | `Congestion.Network.Regional.edge_records` | Write the forest input from nonzero flow entries in ordinary edge order. |
| [Algorithms.Graph.FairFlow.BuildLevels](../Algorithms/Graph/FairFlow/BuildLevels.lean) | `Congestion.Network.LevelOrder.run` | Refine the input partitions and emit the owner table in one RAM execution. |
| [Algorithms.Graph.FairFlow.OwnerRun](../Algorithms/Graph/FairFlow/OwnerRun.lean) | `Congestion.Network.Certificate.owner_answer` | Certify the solver in the row order produced by the machine. |
| [Algorithms.Graph.FairFlow.StreamLevels](../Algorithms/Graph/FairFlow/StreamLevels.lean) | `Congestion.Network.LevelOrder.stream_spec` | Separate the partition scan, output page and scratch addresses. |
| [Algorithms.Graph.FairFlow.Header](../Algorithms/Graph/FairFlow/Header.lean) | `Congestion.Network.Balance.layout_header` | Compute the solver register header from sizes and settings alone. |
| [Algorithms.Graph.FairFlow.PrepareLevels](../Algorithms/Graph/FairFlow/PrepareLevels.lean) | `Congestion.Network.LevelOrder.run_from_rows` | Prepare the owner page in memory and execute the restored solver through halt. |
| [Algorithms.Graph.FairFlow.PartitionRun](../Algorithms/Graph/FairFlow/PartitionRun.lean) | `Congestion.Network.Certificate.partition_answer` | Validate cuts and flows from the generated partition arrays in one execution. |
| [Algorithms.Graph.FairFlow.EdgeTable](../Algorithms/Graph/FairFlow/EdgeTable.lean) | `Congestion.Network.gradient_spec`, `Congestion.Network.net_spec` | Compute edge differences and vertex divergence directly from the graph. |
| [Algorithms.Graph.FairFlow.Kernels](../Algorithms/Graph/FairFlow/Kernels.lean) | `Congestion.Network.Dimensions.kernels` | Real-RAM counts for the incidence and test matrices and their transposes. |
| [Algorithms.Graph.FairFlow.PassProgram](../Algorithms/Graph/FairFlow/PassProgram.lean) | `Congestion.Network.Balance.route_program` | Run a residual game on a single RAM, including the matrix products, weight updates, averaging and halt. |
| [Algorithms.Graph.FairFlow.TradeTest](../Algorithms/Graph/FairFlow/TradeTest.lean) | `Congestion.Network.Balance.testTrade_spec` | Anchor prices, allocate the budget and score the resulting flow. |
| [Algorithms.Graph.FairFlow.Probe](../Algorithms/Graph/FairFlow/Probe.lean) | `Congestion.Network.Balance.probeGame_spec` | Execute the cut-or-flow probe with early termination on the first certificate. |
| [Algorithms.Graph.FairFlow.Theory.Validation](../Algorithms/Graph/FairFlow/Theory/Validation.lean) | `Congestion.Network.validationScore_zero` | Detect separation, capacity, conservation and fairness failures by a nonnegative score. |
| [Algorithms.Graph.FairFlow.FairProgram](../Algorithms/Graph/FairFlow/FairProgram.lean) | `Congestion.Network.Balance.fair_program` | Run and check a fair cut and flow from prepared sparse tables through halt. |
| [Algorithms.Graph.FairFlow.Theory.TestLevels](../Algorithms/Graph/FairFlow/Theory/TestLevels.lean) | `Congestion.Network.compactLayers` | Assign a level to each distinct compact test. |
| [Algorithms.Graph.FairFlow.Theory.RowOrder](../Algorithms/Graph/FairFlow/Theory/RowOrder.lean) | `Congestion.Network.signedOrder_val` | Number both orientations consecutively after excluding the singleton from the signed tests. |
| [Algorithms.Graph.FairFlow.Theory.OwnerPattern](../Algorithms/Graph/FairFlow/Theory/OwnerPattern.lean) | `Congestion.Network.signedPositions_order` | Expand seed owners into positive and negative test entries, omitting the extra singleton. |
| [Algorithms.Graph.FairFlow.BuildForest](../Algorithms/Graph/FairFlow/BuildForest.lean) | `Congestion.Network.Balance.buildForest_spec` | Generate both orientations of every edge, initialize the traversal stack, and form the terminal demand from two indices. |
| [Algorithms.Graph.FairFlow.BuildEdges](../Algorithms/Graph/FairFlow/BuildEdges.lean) | `Congestion.Network.Balance.buildEdges_spec` | Derive boundary records and capacities from one edge array. |
| [Algorithms.Graph.FairFlow.BuildSeed](../Algorithms/Graph/FairFlow/BuildSeed.lean) | `Congestion.Network.Balance.makeSeed_spec` | Build the seed matrix from the owner labels in solver workspace. |
| [Algorithms.Graph.FairFlow.BuildSigned](../Algorithms/Graph/FairFlow/BuildSigned.lean) | `Congestion.Network.Balance.makeSigned_spec` | Write both the signed matrix and cost keys from the seed matrix in solver workspace. |
| [Algorithms.Graph.FairFlow.OwnerTables](../Algorithms/Graph/FairFlow/OwnerTables.lean) | `Congestion.Network.Balance.signedCells_eq` | Use the same permutation for the signed memberships and their cost indices. |
| [Algorithms.Graph.FairFlow.BuildProgram](../Algorithms/Graph/FairFlow/BuildProgram.lean) | `Congestion.Network.Balance.layout_program`, `Congestion.Network.Balance.assemble_spec` | Build seed costs and the signed test matrix, then compute, check and export a cut and flow in one execution. |
| [Algorithms.Graph.FairFlow.Query](../Algorithms/Graph/FairFlow/Query.lean) | `Congestion.Network.Balance.install_spec`, `Congestion.Network.Balance.install_source` | Build the source singleton in a terminal-independent owner table with one indexed write. |
| [Algorithms.Graph.FairFlow.ForestWalk](../Algorithms/Graph/FairFlow/ForestWalk.lean) | `Congestion.Network.Balance.ForestScan.discover_spec` | Construct the reverse discovery sequence from both orientations of the edges. |
| [Algorithms.Graph.FairFlow.RepairProgram](../Algorithms/Graph/FairFlow/RepairProgram.lean) | `Congestion.Network.Balance.exact_program` | Repeat residual games, discover a spanning forest and route the remaining imbalance exactly. |
| [Algorithms.Graph.FairFlow.Construction](../Algorithms/Graph/FairFlow/Construction.lean) | `Congestion.Network.Input.scheduled` | Joint probability, computed fair calls and work on a single tape. The local price remains a parameter. |
| [Algorithms.Graph.Congestion.Apply](../Algorithms/Graph/Congestion/Apply.lean) | `Congestion.Network.Input.evaluates` | Apply the sampled family and its transpose through halt. [Closed cut regression](../Tests/Graph/Congestion.lean). |
| [Algorithms.Graph.Congestion.BuildLayer](../Algorithms/Graph/Congestion/BuildLayer.lean) | `Congestion.Network.Play.append_run` | Two weighted-scatter executions for each new projection layer, with a persistent stack of earlier operators. |
| [Algorithms.Graph.Congestion.Game](../Algorithms/Graph/Congestion/Game.lean) | `Congestion.Network.Input.projection_run` | Projection and pruning calls, weighted splits and forest phases, with separately prepared inputs. |
| [Algorithms.Graph.DynamicForest.PathRoot](../Algorithms/Graph/DynamicForest/PathRoot.lean) | `DynamicForest.Index.Valid.exposed_root` | Given the stored exposed path, return its forest root without changing memory. |
| [Algorithms.Graph.DynamicForest.PathProgram](../Algorithms/Graph/DynamicForest/PathProgram.lean) | `DynamicForest.Machine.root_program` | Expose a path and halt with its root vertex address. Includes the assembled program and peak storage. |
| [Algorithms.Graph.DynamicForest.PathInput](../Algorithms/Graph/DynamicForest/PathInput.lean) | `DynamicForest.Machine.root_from_input` | Root query from singleton paths and arbitrary forest links. |
| [Algorithms.Graph.DynamicForest.PathReplay](../Algorithms/Graph/DynamicForest/PathReplay.lean) | `DynamicForest.Machine.replay_spec` | Process legal queries, links and cuts from a list input and return all roots in order. |
| [Algorithms.Graph.DynamicForest.PathQueries](../Algorithms/Graph/DynamicForest/PathQueries.lean) | `Congestion.Network.path_program` | Run the signed extraction topology trace on the flat RAM. |
| [Algorithms.Graph.DynamicForest.PathInspect](../Algorithms/Graph/DynamicForest/PathInspect.lean) | `DynamicForest.Machine.drainPath_spec`, `DynamicForest.Machine.inspect_spec` | Send a capped amount along a weighted path and locate both endpoints of an exhausted edge. |
| [Algorithms.Graph.Congestion.EngineRaw](../Algorithms/Graph/Congestion/EngineRaw.lean) | `Congestion.Network.Extractor.sparse_program` | Build the outgoing lists and source stack from sparse signed records and extract shipments through halt. |
| [Algorithms.Graph.Congestion.EngineInitialize](../Algorithms/Graph/Congestion/EngineInitialize.lean) | `Congestion.Network.Extractor.initializeForest_spec`, `Congestion.Network.Extractor.EmptyForest.reuse` | Initialize one empty forest and reuse it across regional vertex and edge orderings. |
| [Algorithms.Graph.Congestion.EngineCall](../Algorithms/Graph/Congestion/EngineCall.lean) | `Congestion.Network.Extractor.borrow` | Extract a sparse shipment list and restore the borrowed forest for the next invocation. |
| [Algorithms.Graph.Congestion.Theory.SupportOrder](../Algorithms/Graph/Congestion/Theory/SupportOrder.lean) | `Congestion.Network.flowStack_local` | Skip inactive rows when scanning signed flows into the extractor. |
| [Algorithms.Graph.Congestion.EngineCost](../Algorithms/Graph/Congestion/EngineCost.lean) | `Congestion.Network.Extractor.extract_program` | Signed matching extraction through halt with a sparse shipment list and an instruction bound. |
| [Algorithms.Graph.DynamicForest.PathBottleneck](../Algorithms/Graph/DynamicForest/PathBottleneck.lean) | `DynamicForest.Machine.bottleneck_program` | Load a positive weighted forest, send a capped amount and report every exhausted child exactly once through halt. |
| [Algorithms.Graph.DynamicForest.PathAssign](../Algorithms/Graph/DynamicForest/PathAssign.lean) | `DynamicForest.Machine.linkWeighted_spec` | Link a root with a new edge weight on the same RAM. |
| [Algorithms.Graph.Congestion.Prune](../Algorithms/Graph/Congestion/Prune.lean) | `Congestion.Network.Input.prune_run` | Run every pruning level on the RAM and return the mask used by the trimming call. |
| [Algorithms.Graph.Congestion.SplitRounds](../Algorithms/Graph/Congestion/SplitRounds.lean) | `Congestion.Network.Input.scan_run` | Charge every measured weighted split on a game tape and the final pruning passes. |
| [Algorithms.Graph.Congestion.MatchingRun](../Algorithms/Graph/Congestion/MatchingRun.lean) | `Congestion.Network.Input.extract_runs` | Charge each active round for extracting the sparse stream that determines its reply. |
| [Algorithms.Graph.Congestion.Construction](../Algorithms/Graph/Congestion/Construction.lean) | `Congestion.Network.Input.metered` | Joint correctness and work for the full tape, conditional on fair and local prices. |
| [Algorithms.Graph.Congestion.Prepare](../Algorithms/Graph/Congestion/Prepare.lean) | `Congestion.Network.degree_run`, `Congestion.Network.prepare_levels` | Accumulate local boundary degrees and global block capacities from encoded incidence streams. |
| [Algorithms.Graph.Congestion.Refinement](../Algorithms/Graph/Congestion/Refinement.lean) | `Congestion.Refinement.run`, `Congestion.Refinement.scan_frame`, `Congestion.Refinement.position_spec` | Read partition labels and build all suffix refinements from right to left in place. |
| [Algorithms.Graph.Congestion.WriteLabels](../Algorithms/Graph/Congestion/WriteLabels.lean) | `Congestion.Network.write_level` | Append a generated level to the array of earlier partitions. |
| [Algorithms.Graph.Congestion.InstallLevel](../Algorithms/Graph/Congestion/InstallLevel.lean) | `Congestion.Network.installLevel_spec` | Append one partition row directly from the vertex lists of terminal regions. |
| [Algorithms.Graph.Congestion.SplitRegion](../Algorithms/Graph/Congestion/SplitRegion.lean) | `Congestion.Network.split_region` | Produce the two child lists of a recursive region from a membership mask. |
| [Algorithms.Graph.Congestion.RepackRegion](../Algorithms/Graph/Congestion/RepackRegion.lean) | `Congestion.Network.repack_spec` | Replace a region by its two ordered children in place using one temporary array. |
| [Algorithms.Graph.Congestion.RegionLoop](../Algorithms/Graph/Congestion/RegionLoop.lean) | `Congestion.Network.Traversal.controller_spec` | Run the stack controller, charging each local decision only at positive remaining depth. |
| [Algorithms.Graph.Congestion.DecideRegion](../Algorithms/Graph/Congestion/DecideRegion.lean) | `Congestion.Network.Traversal.decideRegion_spec` | Skip zero-weight regions and select both child depths given the cut mask and two weights. |
| [Algorithms.Graph.Congestion.MeasureRegion](../Algorithms/Graph/Congestion/MeasureRegion.lean) | `Congestion.Network.Traversal.measure_spec` | Compute a region weight from linked incidence lists and restricted labels. |
| [Algorithms.Graph.Congestion.RunLevel](../Algorithms/Graph/Congestion/RunLevel.lean) | `Congestion.Network.Traversal.level_spec` | Initialize the root, execute the stack controller and append one partition row. |
| [Algorithms.Graph.Congestion.RunHierarchy](../Algorithms/Graph/Congestion/RunHierarchy.lean) | `Congestion.Network.Traversal.hierarchy_spec` | Execute all levels with one local decision routine and a shared workspace. |
| [Algorithms.Graph.Congestion.WeightedHierarchy](../Algorithms/Graph/Congestion/WeightedHierarchy.lean) | `Congestion.Network.Traversal.weightedHierarchy` | Compute all parent weights and emit the identity and generated rows given positive-weight splits. |
| [Algorithms.Graph.Congestion.WeightColumn](../Algorithms/Graph/Congestion/WeightColumn.lean) | `Congestion.Network.Traversal.WeightInput.column` | Write individual regional weights and restore the sparse label table using the aggregate scan framework. |
| [Algorithms.Graph.Congestion.MaskedHierarchy](../Algorithms/Graph/Congestion/MaskedHierarchy.lean) | `Congestion.Network.Traversal.maskedHierarchy` | Compute both region weights and all raw levels given a routine that produces the trim mask. |
| [Algorithms.Graph.Congestion.BuildAdjacency](../Algorithms/Graph/Congestion/BuildAdjacency.lean) | `Congestion.Network.Incidences.build_spec` | Convert encoded edges to linked adjacency lists using two nodes per edge, including loops. |
| [Algorithms.Graph.Congestion.GraphHierarchy](../Algorithms/Graph/Congestion/GraphHierarchy.lean) | `Congestion.Network.Traversal.fromGraph_spec` | Build adjacency lists, initialize label storage and run all levels from graph arrays given a local trim routine. |
| [Algorithms.Graph.Congestion.RegionDraw](../Algorithms/Graph/Congestion/RegionDraw.lean) | `Congestion.Network.Traversal.Reached.draw`, `Congestion.Network.Traversal.Reached.visit` | Locate the random draw and the corresponding certified visit for each active region. |
| [Algorithms.Graph.Congestion.Positive](../Algorithms/Graph/Congestion/Positive.lean) | `Congestion.Network.Input.positive_run` | Charge the external solver for the compact graph and the actual restricted family. |
| [Algorithms.Graph.Congestion.Work](../Algorithms/Graph/Congestion/Work.lean) | `Congestion.Network.Input.nearly_linear`, `Congestion.Network.Input.metered_flow` | Explicit powers of input bit length under polynomial external prices. |
| [Algorithms.Graph.Congestion.Theory.Optimize](../Algorithms/Graph/Congestion/Theory/Optimize.lean) | `Congestion.Network.exists_approximator` | A fixed family with logarithmically many levels in total capacity. [Paper and proof map](CONGESTION.md). |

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
approximation are different conclusions. See the [uniform guide](../Applications/Cut/Uniform/README.md)
and [sparse solver notes](history/SPARSE_SOLVER.md) for the representations.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Applications.Cut.Uniform.Score.List](../Applications/Cut/Uniform/Score/List.lean) | `RAM.scoreList_work` | Valid listed side on n vertices and m edges. Build membership and score in O(n+m+1). [Example](../Tests/Cut/Uniform/Cuts.lean). |
| [Applications.Cut.Uniform.LocalSearch.PassWork](../Applications/Cut/Uniform/LocalSearch/PassWork.lean) | `RAM.Improve.call`, `RAM.Improve.run` | One in-place pass on a valid cut, 17m+6n+32+n(17m+6n+44). |
| [Applications.Cut.Uniform.LocalSearch.Work](../Applications/Cut/Uniform/LocalSearch/Work.lean) | `RAM.Improve.correct`, `RAM.Improve.Search.run`, `RAM.Improve.Search.work` | Repeat to local optimality. For r improving passes and P=n(17m+6n+44)+4, pay 17m+6n+31+P+r(P+2). [Client](../Tests/Cut/Uniform/LocalSearch.lean). |
| [Applications.Cut.Uniform.Reference.Theory.Generated](../Applications/Cut/Uniform/Reference/Theory/Generated.lean) | `Work.generated` | Randomized preparation and the fast controller. [Probability and quality bounds](CONGESTION.md#randomized-construction). |
| [Applications.Cut.Uniform.Reference.Theory.BottomUp](../Applications/Cut/Uniform/Reference/Theory/BottomUp.lean) | `Work.bottomUp` | Polylogarithmic round bound from the graph hypotheses. Setup cost is conditional. [Examples](../Tests/Cut/Uniform/Congestion.lean). |
| [Applications.Cut.Uniform.Reference.TurnInputs](../Applications/Cut/Uniform/Reference/TurnInputs.lean) | `RAM.Numerical.Board.Pending.generate_spec` | Connect adaptive solves, walk weights, solver tickets and independent probes to the numerical input law. |
| [Applications.Cut.Uniform.Solver.Walk.Sketch](../Applications/Cut/Uniform/Solver/Walk/Sketch.lean) | `RAM.Walk.sketch_spec` | Compute the numerical game’s median vector from Cauchy rows and shared tickets. |
| [Applications.Cut.Uniform.Solver.Walk.Loop](../Applications/Cut/Uniform/Solver/Walk/Loop.lean) | `RAM.Walk.powerLoop_spec` | Test centered rounded vectors in order using one solver table. |
| [Applications.Cut.Uniform.Solver.Walk.Call](../Applications/Cut/Uniform/Solver/Walk/Call.lean) | `RAM.Walk.call_spec` | Run another checked walk solve while preserving the shared tickets. |
| [Applications.Cut.Uniform.Trials.Decoder.Online](../Applications/Cut/Uniform/Trials/Decoder/Online.lean) | `Grid.Coordinates.Decoder.batch_spec` | Draw and decode a Gaussian row and the Cauchy rows in live memory. |
| [Applications.Cut.Uniform.Reference.Power](../Applications/Cut/Uniform/Reference/Power.lean) | `RAM.Numerical.Board.Sampled.power` | Identify the first passing vector and keep all probes for the sketch branch. |
| [Applications.Cut.Uniform.Reference.Branch](../Applications/Cut/Uniform/Reference/Branch.lean) | `RAM.Numerical.Board.Pending.turn` | Update the mask or the live weights according to the first-hit test. |
| [Applications.Cut.Uniform.Fixed.Verified](../Applications/Cut/Uniform/Fixed/Verified.lean) | `RAM.Fixed.verified_simple`, `RAM.Fixed.verified`, `RAM.Fixed.Correct` | Verify a single fair-bit program with constant register count, logarithmic word width and nearly linear time and workspace across all dimensions. |
| [Applications.Cut.Uniform.Family.Bounds](../Applications/Cut/Uniform/Family/Bounds.lean) | `RAM.Family.verified_simple`, `RAM.Family.verified`, `RAM.Family.program_length`, `RAM.Family.word_width` | Bound the dimension-indexed reference program by O(log² n) instructions including halt and logarithmic word width. |
| [Applications.Cut.Uniform.Family.Run](../Applications/Cut/Uniform/Family/Run.lean) | `RAM.Family.correct`, `RAM.Family.time_le` | Run the dimension-indexed program on the original graph through the halt that returns the winning mask. |
| [Applications.Cut.Uniform.Reference.Complete](../Applications/Cut/Uniform/Reference/Complete.lean) | `RAM.Hierarchy.complete` | Verify the complete game for the branch specialized to the measured hierarchy scale. |
| [Applications.Cut.Uniform.Reference.Controller](../Applications/Cut/Uniform/Reference/Controller.lean) | `RAM.Numerical.Board.Playing.run` | Repeat the numerical game until the labels are exhausted, charging risk only for the turns reached. |
| [Applications.Cut.Uniform.Reference.FirstTurn](../Applications/Cut/Uniform/Reference/FirstTurn.lean) | `RAM.Hierarchy.firstTurn`, `RAM.Hierarchy.firstTurnTime_le` | Run the original input through one complete numerical turn with one fair-bit source and one clock. |
| [Applications.Cut.Uniform.Reference.Rated](../Applications/Cut/Uniform/Reference/Rated.lean) | `RAM.Numerical.Board.Pending.continue_rates` | Retain the priced board and the final occupation vector for a continuation. |
| [Applications.Cut.Uniform.Solver.Iterations](../Applications/Cut/Uniform/Solver/Iterations.lean) | `RAM.RateLoop.iterations_spec` | Feed rounded outputs into successive checked requests in one region. |
| [Applications.Cut.Uniform.Reference.PreparedGame](../Applications/Cut/Uniform/Reference/PreparedGame.lean) | `RAM.Hierarchy.numerical`, `RAM.Hierarchy.deadline_le`, `RAM.Hierarchy.Contract.continueWith` | Run from the original graph through preparation of the first checked solver request and apply the numerical guarantee to the same partitions. |
| [Applications.Cut.Uniform.Reference.FirstRequest](../Applications/Cut/Uniform/Reference/FirstRequest.lean) | `RAM.Numerical.Board.Loaded`, `RAM.Hierarchy.loaded` | Prepare the initial occupation vector and checked request with the game's parameters. |
| [Applications.Cut.Uniform.Solver.Assembly.Request](../Applications/Cut/Uniform/Solver/Assembly/Request.lean) | `RAM.Assembly.request_spec` | Use the current occupation and half-degrees to prepare a rate solve. |
| [Algorithms.Laplacian.Variants.Grid.Restore](../Algorithms/Laplacian/Variants/Grid/Restore.lean) | `Elim.Incidence.Machine.Stream.restore_spec` | Restore a checked solver’s private pool from an immutable source. |
| [Algorithms.Graph.Sweep.Resident](../Algorithms/Graph/Sweep/Resident.lean) | `Sweep.resident_spec` | Use a private ordered sweep to replace a cut mask. |
| [Algorithms.Graph.Incidence.Rayleigh](../Algorithms/Graph/Incidence/Rayleigh.lean) | `Edges.rayleigh_spec` | Compute energy and squared norm from resident arrays. |
| [Algorithms.Graph.Incidence.WeightedAt](../Algorithms/Graph/Incidence/WeightedAt.lean) | `Edges.weightedAt_spec` | Compute weighted sums or differences of the endpoint values. |
| [Algorithms.Laplacian.Variants.Grid.Request](../Algorithms/Laplacian/Variants/Grid/Request.lean) | `Elim.Incidence.Machine.Stream.storeRequest_spec` | Encode a checked shifted system from resident columns using the [record writer](../Computation/Record/Prefix.lean). |
| [Applications.Cut.Uniform.Reference.Physical](../Applications/Cut/Uniform/Reference/Physical.lean) | `RAM.Numerical.Board.Live.first`, `RAM.Numerical.Board.Live.prices` | The index and prices returned by the online machine agree with the game in memory order. |
| [Applications.Cut.Uniform.Game.Pricing](../Applications/Cut/Uniform/Game/Pricing.lean) | `RAM.Numerical.Board.price` | Normalize and price any turn without overwriting its live weights. |
| [Applications.Cut.Uniform.SparseTests.Owners.Incumbent](../Applications/Cut/Uniform/SparseTests/Owners/Incumbent.lean) | `SparseTests.Owners.choose_spec` | Score the numbered tests and retain the first minimum, its value and its mask. [Example](../Tests/Cut/Uniform/OwnerRows.lean). |
| [Applications.Cut.Uniform.Reference.Hierarchy](../Applications/Cut/Uniform/Reference/Hierarchy.lean) | `RAM.Hierarchy.build` | One RAM execution through setup and halt, retaining the original graph, clipped weights and fallback mask. |
| [Applications.Cut.Uniform.Routing.PackRows](../Applications/Cut/Uniform/Routing/PackRows.lean) | `Routing.Partitions.number_rows`, `Routing.Partitions.packRows_spec` | Number proper blocks in physical order and build packed pricing coordinates. |
| [Applications.Cut.Uniform.Rounding.Run](../Applications/Cut/Uniform/Rounding/Run.lean) | `RAM.preprocess_run` | Compute threshold, fallback and both capacity arrays in O((n+m) bits(n)) instructions. |
| [Applications.Cut.Uniform.Solver.Stream](../Applications/Cut/Uniform/Solver/Stream.lean) | `RAM.binary_checked`, `RAM.stream_eq` | Fair bits through the shifted solver's residual verdict and agreement with the indexed solve. |
| [Applications.Cut.Uniform.Rounding.Scales](../Applications/Cut/Uniform/Rounding/Scales.lean) | `RAM.Scales.spec`, `RealCut.factor_le` | Compute rational scales within the original logarithmic approximation factor. |
| [Applications.Cut.Uniform.Rounding.Counters](../Applications/Cut/Uniform/Rounding/Counters.lean) | `RAM.Counters.labels_spec`, `RAM.Counters.fuel_spec`, `RAM.Counters.iterations_spec` | Compute update, sweep and occupation limits. |
| [Applications.Cut.Uniform.Solver.Occupation](../Applications/Cut/Uniform/Solver/Occupation.lean) | `RAM.RateLoop.next_occupation`, `SDD.rate_rounded` | Round the occupation vector in place with a verified energy error. |
| [Applications.Cut.Uniform.Trials.Theory.ProbeLaw](../Applications/Cut/Uniform/Trials/Theory/ProbeLaw.lean) | `Grid.Coordinates.probes_risk` | Control the risk of independent coordinate searches at the current walk. |
| [Applications.Cut.Uniform.Reference.ProbeBudget](../Applications/Cut/Uniform/Reference/ProbeBudget.lean) | `RAM.probe_source`, `RAM.probe_budget` | Generate and decode the Gaussian and Cauchy buffer with a counted halt. |
| [Applications.Cut.Uniform.Reference.Tickets](../Applications/Cut/Uniform/Reference/Tickets.lean) | `RAM.ticket_source`, `RAM.stream_width`, `RAM.ticket_and_solve` | Random word law and combined source and consumer budgets for each solver call. |
| [Applications.Cut.Uniform.Reference.Numerical](../Applications/Cut/Uniform/Reference/Numerical.lean) | `RAM.numerical`, `RAM.solverReservation_le` | Online hierarchy and adaptive numerical game. The returned cut meets both original-graph guarantees with failure at most n⁻³. |
| [Applications.Cut.Uniform.Game.NumericalRisk](../Applications/Cut/Uniform/Game/NumericalRisk.lean) | `RAM.Numerical.controller`, `RAM.Numerical.risk` | Iterate timed solves, sweeps and weight updates with fresh probe batches. |
| [Applications.Cut.Uniform.Reference.Deadline](../Applications/Cut/Uniform/Reference/Deadline.lean) | `RAM.priced`, `RAM.solveDeadline_le` | Measured reference game with the online hierarchy, finite draw buffer and checked solve deadline. Failure including solver allowance is at most n⁻³. |
| [Applications.Cut.Uniform.Solver.Schedule](../Applications/Cut/Uniform/Solver/Schedule.lean) | `RAM.PricedState.schedule`, `RAM.PricedState.turn` | Bound the risk of numerical failures over the game cap using the sparse price pass. |
| [Applications.Cut.Uniform.Solver.RoundedWalk](../Applications/Cut/Uniform/Solver/RoundedWalk.lean) | `RAM.WalkCall.Branches.original` | Combine input rounding and solve errors in both branches of a walk. |
| [Applications.Cut.Uniform.Solver.RateCall](../Applications/Cut/Uniform/Solver/RateCall.lean) | `RAM.RateLoop.call`, `RAM.Adaptive.solves` | Adaptive rate solves and one shared walk supply for both numerical branches. |
| [Applications.Cut.Uniform.Rounding.Capacity](../Applications/Cut/Uniform/Rounding/Capacity.lean) | `RAM.capacity_call` | Clip and round one edge given the clipping thresholds. |
| [Applications.Cut.Uniform.Reference.Generated](../Applications/Cut/Uniform/Reference/Generated.lean) | `RAM.generated`, `RAM.controllerRisk` | Sample a hierarchy, run the controller, compare on original weights. Failure including timeouts is at most 2⁻ᵇ + n⁻ᶜ. |
| [Applications.Cut.Uniform.Reference.Scheduled](../Applications/Cut/Uniform/Reference/Scheduled.lean) | `RAM.scheduled` | Supply the computed solver and the sign generator. The setup budget retains a local preparation price. |
| [Applications.Cut.Uniform.Reference.Policy](../Applications/Cut/Uniform/Reference/Policy.lean) | `RAM.reference` | Connected positive loop-free input, n≥2, m≤n². O(√log n) approximation with failure ≤ n⁻ᶜ. The policy limit ≤ 5n³⁹ counts rounds. |
| [Applications.Cut.Uniform.Game.MeasuredWork](../Applications/Cut/Uniform/Game/MeasuredWork.lean) | `Game.verified` | Conditional work of the fast reduction under routing, setup and solve hypotheses. The general planner and continuous draws remain outside the RAM costs. |
| [Applications.Cut.Uniform.Solver.NearLinearWork](../Applications/Cut/Uniform/Solver/NearLinearWork.lean) | `RAM.expected_near`, `RAM.nearWork` | Positive shifts and supplied tickets under the specified law. Expected checked trial ≤ 16,000,000 times `nearWork`. [Examples](../Tests/Cut/Uniform/NearLinear.lean). |
| [Applications.Cut.Uniform.Complexity.Theory.Capped](../Applications/Cut/Uniform/Complexity/Theory/Capped.lean) | `Work.capped` | Transfer to a causal approximate randomized solver under its numerical, success and time hypotheses. A tail bound alone does not implement a timeout. |

For nonuniform cut open `SC`. Here m counts
trials. See [the reduction guide](../Applications/Cut/Nonuniform/README.md) for the
input-height measure U, demand conditions and precision.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Applications.Cut.Nonuniform.Reduction.Theory.EndToEnd](../Applications/Cut/Nonuniform/Reduction/Theory/EndToEnd.lean) | `freeCut`, `fromBits`, `run`, `rounding_reduction` | Check components before rounding. Without a free cut, need a certified rational SDP point and fair bits for the guarantee. [Path trial](../Tests/Cut/Nonuniform/Rounding.lean). |
| [Applications.Cut.Nonuniform.Components.Work](../Applications/Cut/Nonuniform/Components/Work.lean) | `Scores.Component.work` | Find a free cut from weight matrices, O(n⁴+1). [Disconnected input](../Tests/Cut/Nonuniform/Components.lean). |
| [Applications.Cut.Nonuniform.Score.Work](../Applications/Cut/Nonuniform/Score/Work.lean) | `Scores.work` | Select the best eligible threshold from m score rows in 21+12n+m(17+21n+18n³). [Ties](../Tests/Cut/Nonuniform/Score.lean). |
| [Applications.Cut.Nonuniform.Batch.Work](../Applications/Cut/Nonuniform/Batch/Work.lean) | `BatchRAM.work` | Raw rational Gram data, entry bound, weights and tape. For symmetric PSD input at the stated height, ≤ 2000(U+1)⁶. [Batch example](../Tests/Cut/Nonuniform/Batch.lean). |
| [Applications.Cut.Nonuniform.Supply.Reduction](../Applications/Cut/Nonuniform/Supply/Reduction.lean) | `Tapes.reduction` | Conditional reduction with confidence t and failure ≤ 2⁻ᵗ. Add 6k+7 for k fair bits. Excludes SDP optimization and transfer between machines. |
| [Applications.Cut.Nonuniform.Solver.Theory.Point](../Applications/Cut/Nonuniform/Solver/Theory/Point.lean) | `Solver.point_spec`, `Solver.success` | Compute a rational point satisfying the rounding theorem from the weight tables. |
| [Applications.Cut.Nonuniform.Solver.Binary.Machine](../Applications/Cut/Nonuniform/Solver/Binary/Machine.lean) | `Solver.Request.machine` | Polynomial binary time and space including the solver, fair bits, transfers and output. |

## Matrix discrepancy

Open `MatrixDiscrepancy`. The [signing theorem](../Applications/Discrepancy/Signing/Theory/Existence.lean)
is independent of the implementation. The [arithmetic guide](../Applications/Discrepancy/README.md#what-is-timed)
lists the operands of each timed call.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Applications.Discrepancy.Rounding.RoundWork](../Applications/Discrepancy/Rounding/RoundWork.lean) | `Algorithm.Input.round_correct`, `Algorithm.Input.round_calls`, `Algorithm.Input.polynomial` | Gaussian-rational rounding. The stated search and update budget is polynomial in the algorithm limit. Trajectory data, potential evaluation and sign reconstruction are separate obligations. |
| [Applications.Discrepancy.Rounding.TrialTest](../Applications/Discrepancy/Rounding/TrialTest.lean) | `Algorithm.TrialTest.run`, `Algorithm.TrialTest.work` | Compare three supplied ordered-field operands in ≤ 12 steps. [Equality and rejection](../Tests/Discrepancy/TrialTest.lean). |
| [Applications.Discrepancy.Gaussian.Determinant.Work](../Applications/Discrepancy/Gaussian/Determinant/Work.lean) | `Gaussian.Exact.RAM.determinant_work` | Exact Gaussian-rational determinant, 16n³+35n+17. [Checks](../Tests/Discrepancy/Determinant.lean). |
| [Applications.Discrepancy.Gaussian.Inverse.Work](../Applications/Discrepancy/Gaussian/Inverse/Work.lean) | `Gaussian.Exact.RAM.Double.inverse_work` | Total inverse via doubled real dimension, 384n³+204n²+46n+46. |
| [Applications.Discrepancy.Gaussian.Interpolation.Work](../Applications/Discrepancy/Gaussian/Interpolation/Work.lean) | `Gaussian.Exact.RAM.Interpolation.coefficients_work` | Characteristic polynomial from raw entries in O(n⁴+1). |
| [Applications.Discrepancy.Gaussian.Taylor.Work](../Applications/Discrepancy/Gaussian/Taylor/Work.lean) | `Gaussian.Exact.RAM.Translate.decides`, `Gaussian.Exact.RAM.Translate.psd_work` | PSD decision on Hermitian input using the polynomial and quadratic translation. [Checks](../Tests/Discrepancy/Taylor.lean). |
| [Applications.Discrepancy.Gaussian.Dyadic.Work](../Applications/Discrepancy/Gaussian/Dyadic/Work.lean) | `Gaussian.Exact.RAM.Dyadic.execute`, `Gaussian.Exact.RAM.Dyadic.approximates` | Dyadic search, O(1+n⁴+H(n²+1)+H²) at height H. Approximation requires nonzero PSD input. |

## Bit complexity

Open `BitComplexity`. The [comparison](../Algorithms/Matrix/DotProduct/README.md#comparing-the-two-tape-algorithms)
explains the two input formats. The bit budget for one encoding does not
include conversion from the other.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Algorithms.Matrix.DotProduct.Theory.IntegerDot](../Algorithms/Matrix/DotProduct/Theory/IntegerDot.lean) | `IntegerDot.Small`, `IntegerDot.partialSum`, `IntegerDot.fits` | Magnitudes < 2ᵇ. Signed partial sums fit 2b+⌈log₂(n+1)⌉+2 bits. |
| [Foundations.Arithmetic.Fraction](../Foundations/Arithmetic/Fraction.lean) | `Fraction.Fits.div_bound`, `Fraction.growth_bits` | Unreduced division uses b+c bits for b- and c-bit operands. [Total division](../Tests/Bits/Fractions.lean). |
| [Algorithms.Matrix.DotProduct.Streaming.TapeDot](../Algorithms/Matrix/DotProduct/Streaming/TapeDot.lean) | `Bit.tapeDot` | Signed stream and six blank work tapes, ≤ 146(n+1)(b+⌈log₂(n+2)⌉)² ticks. |
| [Computation.Bits.Compilation.RAM.SizeBound](../Computation/Bits/Compilation/RAM/SizeBound.lean) | `Wire.RAM.transfer`, `Wire.RAM.table_time` | Simulate a successful rational execution. The structural bound includes store lengths, wire sizes and execution length. [Wire examples](../Tests/Bits/Wire.lean). |
| [Computation.Bits.Compilation.RAM.BinaryCell](../Computation/Bits/Compilation/RAM/BinaryCell.lean) | `Wire.RAM.Binary.step_polyTime`, `Wire.RAM.Binary.wire_step_polyTime`, `Wire.RAM.Binary.reduce_test` | Binary words, reduced rational arithmetic and conversion of framed unary cell inputs. [Tests](../Tests/Bits/BinaryCell.lean). |
| [Algorithms.Matrix.DotProduct.Time](../Algorithms/Matrix/DotProduct/Time.lean) | `Wire.RAM.compiledDot`, `Wire.RAM.twoMachines` | Raw encoded vectors, time `dotTime n b` including lookup and halt. |

## Machine proofs

Open `RAMLib`. Follow [negation](../Computation/Algebraic/Negation.lean) for a
first proof and the [RAM guide](../Computation/README.md) for scratch, width,
sampler and register conventions.

| Module | Try with `#check` | Meaning and cost |
|---|---|---|
| [Computation.RAM.Bounds](../Computation/RAM/Bounds.lean) | `word_capacity`, `size_fits` | Convert a logarithmic word width into room for polynomial addresses. |
| [Computation.RAM.Composition](../Computation/RAM/Composition.lean) | `Solves` | Choose one permitted answer for all admitted widths and scratch states. |
| [Computation.RAM.Realization](../Computation/RAM/Realization.lean) | `Realizes.view` | Read an existing output through a different representation with the same code, instruction budget and effects. |
| [Computation.Algebraic.Negation](../Computation/Algebraic/Negation.lean) | `Algebraic.Negation.program_spec`, `Algebraic.Negation.opposite_work` | Load, negate, store and halt. Four instructions. |
| [Algorithms.Structures.Traversal.BucketInsert](../Algorithms/Structures/Traversal/BucketInsert.lean) | `Algebraic.BucketTable.Holds.insert` | Insert a fresh three-cell record at the head of one linked stack. |
| [Algorithms.Structures.Traversal.BuildBuckets](../Algorithms/Structures/Traversal/BuildBuckets.lean) | `Algebraic.BucketTable.Building.insert`, `Algebraic.BucketTable.Building.finish` | Build linked stacks in uninitialized storage with a single advancing cursor. |
| [Algorithms.Structures.ColumnScatter](../Algorithms/Structures/ColumnScatter.lean) | `Algebraic.Column.scatter_spec` | Scatter a sparse vector and keep its keys as a stack. |
| [Algorithms.Streams.WordScatter](../Algorithms/Streams/WordScatter.lean) | `Algebraic.WordScatter.scatter_spec` | Install an indexed word column from records while preserving other cells. |
| [Computation.Storage.Journal.Invoke](../Computation/Storage/Journal/Invoke.lean) | `Algebraic.Journal.invoke`, `Algebraic.Journal.call_size` | Execute a subroutine on ten registers and undo writes to its protected memory prefix. |
| [Computation.Storage.Exchange.Invoke](../Computation/Storage/Exchange/Invoke.lean) | `Algebraic.Exchange.run`, `Algebraic.Exchange.invoke` | Swap the addresses of two RAM ranges and borrow a protected prefix for a subroutine. |
| [Computation.Algebraic.Credit](../Computation/Algebraic/Credit.lean) | `Algebraic.Column.credit_spec` | Add a field value to an indexed entry while preserving the other keys. |
| [Computation.Parameters.Compile](../Computation/Parameters/Compile.lean) | `Parameters.Template.compile` | Replace varying word and rational literals by fixed code that reads parameters from registers. |
| [Computation.Parameters.Cache.CPU](../Computation/Parameters/Cache/CPU.lean) | `Parameters.Template.costed` | Pay once for measured arguments, then run a deterministic continuation at unit cost. |
| [Computation.Parameters.Cache.Metered](../Computation/Parameters/Cache/Metered.lean) | `Parameters.Metered.compile` | Preserve word-table bit budgets during compilation, including fault and timeout prefixes. |
| [Computation.Parameters.Counter](../Computation/Parameters/Counter.lean) | `Parameters.Uniform.sequence` | Compile a variable number of adaptive calls to one counted loop with a runtime index. |
| [Algorithms.Streams.Interleave](../Algorithms/Streams/Interleave.lean) | `Algebraic.Record.Prefix.interleave_spec` | Combine three columns into a sequence of triples. |
| [Computation.Record.Index](../Computation/Record/Index.lean) | `Algebraic.Record.atIndex` | Access a record in a contiguous slice with fixed stride. |
| [Computation.Record.Prepend](../Computation/Record/Prepend.lean) | `Algebraic.Record.prepend_spec` | Extend a slice backwards with a fixed record. |
| [Algorithms.Structures.Traversal.Link](../Algorithms/Structures/Traversal/Link.lean) | `Algebraic.Record.link_spec` | Push a record of word and field registers into a linked list. |
| [Algorithms.Structures.Traversal.LinkScan](../Algorithms/Structures/Traversal/LinkScan.lean) | `Algebraic.LinkTable.scan_spec` | Build linked lists of fixed-width records while preserving other regions. |
| [Algorithms.Structures.Traversal.DiscoveryLoop](../Algorithms/Structures/Traversal/DiscoveryLoop.lean) | `Algebraic.Discovery.Ready.walk` | Expand each key once, with optional reporting in reverse order and 36 instructions per item. |
| [Computation.RAM.Invoke](../Computation/RAM/Invoke.lean) | `Registers.invokeWith_spec` | Pass arguments from saved registers to a subroutine on shared memory. |
| [Computation.RAM.AccessSet](../Computation/RAM/AccessSet.lean) | `AtOps.imp`, `WritesIn.seq` | Compose instruction invariants and combine the sets of possible writes across two blocks. |
| [Computation.RAM.AccessFrame](../Computation/RAM/AccessFrame.lean) | `AtOps.invariant`, `WritesIn.frame` | Derive exit invariants and memory preservation from the operations reached at runtime. |
| [Computation.RAM.Counted](../Computation/RAM/Counted.lean) | `Clock.counted` | Bound execution time and peak changed memory from an indexed invariant and a frame for each iteration. |
| [Computation.Algebraic.Select](../Computation/Algebraic/Select.lean) | `Algebraic.selectField_spec`, `Algebraic.setBitIf_spec` | Select a field value or conditionally set a bit in fixed time. |
| [Computation.Algebraic.WordProduct](../Computation/Algebraic/WordProduct.lean) | `Algebraic.wordProduct_spec` | Multiply a word by positive register values. A bound on the final product protects every intermediate result. |
| [Computation.RAM.Nested](../Computation/RAM/Nested.lean) | `Clock.Checked.counted`, `Clock.Checked.advancing` | Nest loops with a peak space bound independent of both iteration counts. |
| [Computation.Algebraic.Checked](../Computation/Algebraic/Checked.lean) | `Algebraic.slice.checked`, `Algebraic.checkedCells` | Return an encoded slice and retain the peak space guarantee through halt. |
| [Computation.Record.VariableFold](../Computation/Record/VariableFold.lean) | `Algebraic.Record.fold_spec`, `Algebraic.Record.foldWithin_spec` | Process variable-length records with exact or bounded cost per record and a proof that unread records survive. |
| [Computation.Record.FixedFold](../Computation/Record/FixedFold.lean) | `Algebraic.Record.fixed_spec` | Read a fixed number of cells per step, with exact cost and a frame for the entire fold. |
| [Computation.Algebraic.PairCredit](../Computation/Algebraic/PairCredit.lean) | `Algebraic.Column.pairCredit_spec` | Credit two endpoints when their keys differ. Collisions take the same time. |
| [Algorithms.Streams.Select](../Algorithms/Streams/Select.lean) | `Algebraic.Record.select_spec` | Emit only records that pass a test, with a frame for the exact output length. |
| [Algorithms.Streams.Gather](../Algorithms/Streams/Gather.lean) | `Algebraic.Record.gather_spec` | Package indexed selection as a writer and check the protected registers once for the loop body. |
| [Computation.Record.Transform](../Computation/Record/Transform.lean) | `Algebraic.Record.transform_spec`, `Algebraic.Record.transformFrame_spec` | Reuse scratch outside protected streams. Transform a stream of nonempty records into variable-length outputs in a disjoint region on either side of the input. |
| [Algorithms.Streams.Broadcast](../Algorithms/Streams/Broadcast.lean) | `Algebraic.Record.broadcast_spec` | Pair each value with the first entry of its stream and skip empty inputs. |
| [Computation.Record.Writer](../Computation/Record/Writer.lean) | `Algebraic.Record.Writer.seq`, `Algebraic.Record.Writer.emit` | Compose output blocks and their memory frames by concatenating slices and adding costs. |
| [Computation.Record.Bookmark](../Computation/Record/Bookmark.lean) | `Algebraic.Record.Writer.bookmark` | Save the boundary between two variable-length streams in a register. |
| [Computation.Record.RepeatWriter](../Computation/Record/RepeatWriter.lean) | `Algebraic.Record.Writer.pattern`, `Algebraic.Record.repeat_spec` | Repeat a fixed mixed record, computing the loop endpoint from the output cursor. |
| [Algorithms.Streams.Project](../Algorithms/Streams/Project.lean) | `Algebraic.Record.Projection.project_spec` | Copy one column from fixed-width records with a runtime stride and column index. |
| [Computation.Record.Build](../Computation/Record/Build.lean) | `Algebraic.Record.tabulate_spec`, `Algebraic.Record.appendScan_spec` | Write fixed-size records from an indexed loop with a shared cursor, cost bound and memory frame. |
| [Computation.Record.Fold](../Computation/Record/Fold.lean) | `Algebraic.Record.collect_spec`, `Algebraic.Record.collectDisjoint_spec` | Read packed records with a moving cursor and write to disjoint ranges before or after the input. |
| [Computation.Record.Template](../Computation/Record/Template.lean) | `Algebraic.Record.Template.write_spec` | Generate records of word sums, rational literals and scaled counters from runtime parameters. |
| [Computation.Record.ScanRight](../Computation/Record/ScanRight.lean) | `Algebraic.Record.scanr_spec`, `Algebraic.Record.scanr_frame` | Scan fixed-width records from right to left in place, preserving the processed suffix. |
| [Algorithms.Structures.Traversal.BucketRead](../Algorithms/Structures/Traversal/BucketRead.lean) | `Algebraic.BucketTable.Holds.fetch` | Read the head record from an indexed collection of linked lists. |
| [Algorithms.Structures.Traversal.BucketFold](../Algorithms/Structures/Traversal/BucketFold.lean) | `Algebraic.BucketTable.Holds.fold` | Accumulate labels and weights along a linked list without changing any memory. |
| [Algorithms.Structures.Traversal.BucketTransform](../Algorithms/Structures/Traversal/BucketTransform.lean) | `Algebraic.BucketTable.Holds.transform` | Write a variable number of cells per linked node while preserving the table and all memory outside the output. |
| [Computation.Algebraic.Debit](../Computation/Algebraic/Debit.lean) | `Algebraic.Column.deduct` | Subtract a field value at an indexed address while preserving the other entries. |
| [Algorithms.Structures.Sequence.PathInstall](../Algorithms/Structures/Sequence/PathInstall.lean) | `Algebraic.PathLookup.fuse`, `Algebraic.PathLookup.chop` | Install encoded parent-table logs for balanced paths, with checked addresses and exact costs. |
| [Algorithms.Structures.Sequence.PathQuery](../Algorithms/Structures/Sequence/PathQuery.lean) | `Algebraic.PathLookup.query` | Apply a log and return the new root address and leaf position. |
| [Algorithms.Structures.Sequence.Flush](../Algorithms/Structures/Sequence/Flush.lean) | `Algebraic.PathNode.publishTwo`, `Algebraic.PathNode.publishThree` | Generate and install parent records from child addresses, counts and minima. |
| [Algorithms.Structures.Sequence.Branches](../Algorithms/Structures/Sequence/Branches.lean) | `Algebraic.PathNode.binary_spec`, `Algebraic.PathNode.ternary_spec` | Build and index a balanced branch given two or three child pointers in 98 or 130 instructions. |
| [Algorithms.Structures.Sequence.OpenNode](../Algorithms/Structures/Sequence/OpenNode.lean) | `Algebraic.PathNode.open_spec` | Load the children and propagate a pending weight change in 39 or 49 instructions. |
| [Algorithms.Structures.Sequence.PathTop](../Algorithms/Structures/Sequence/PathTop.lean) | `Algebraic.PathNode.findRoot_spec`, `Algebraic.PathNode.top_spec` | Reach the root and rank from a vertex pointer, then descend to the rightmost leaf. |
| [Algorithms.Structures.Sequence.PathShift](../Algorithms/Structures/Sequence/PathShift.lean) | `Algebraic.PathNode.shift_spec` | Add a scalar to all weights on a balanced path in ten instructions. |
| [Computation.Record.Basic](../Computation/Record/Basic.lean) | `Algebraic.Record.emit_spec`, `Algebraic.Record.read_spec` | Transfer a fixed record of words and field elements, two instructions per cell. |
| [Algorithms.Structures.Sequence.SpineJoin](../Algorithms/Structures/Sequence/SpineJoin.lean) | `Algebraic.Spine.join_spec`, `Algebraic.Spine.stack_fit` | Join two nonempty indexed paths given root pointers. At most 275b instructions and 2b stack cells for fewer than 2ᵇ distinct vertices. |
| [Algorithms.Structures.Sequence.Concat](../Algorithms/Structures/Sequence/Concat.lean) | `Algebraic.Spine.cat_spec` | Concatenate indexed paths, including empty inputs, while preserving unrelated records and bounding stack writes. |
| [Algorithms.Structures.Sequence.PathSplit](../Algorithms/Structures/Sequence/PathSplit.lean) | `Algebraic.PathCut.splitPath_spec`, `Algebraic.Spine.stack_room` | Split at a given rank in at most 800b²+4 instructions and 4b stack cells. Both outputs retain valid parent tables. |
| [Algorithms.Structures.Sequence.ShelfSplice](../Algorithms/Structures/Sequence/ShelfSplice.lean) | `Algebraic.PathStore.Live.splice_run` | Replace one prefix with another indexed path. The detached prefix and all unrelated paths remain accessible. |
| [Algorithms.Structures.Sequence.PathAdjust](../Algorithms/Structures/Sequence/PathAdjust.lean) | `Algebraic.PathStore.Live.adjust_run` | Charge a prefix up to its minimum and return the rejoined path, winning leaf and both minimum values. |
| [Algorithms.Structures.Traversal.Stack](../Algorithms/Structures/Traversal/Stack.lean) | `Algebraic.Stack.Holds.peek`, `Algebraic.Stack.Holds.drop`, `Algebraic.Stack.Holds.push` | Inspect and update a stack of encoded words or field elements with a next-free cursor. |
| [Algorithms.Structures.Traversal.Records](../Algorithms/Structures/Traversal/Records.lean) | `Algebraic.Stack.Records.push`, `Algebraic.Stack.Records.pop` | Move variable-width records between registers and a contiguous stack in forward field order. |
| [Algorithms.Structures.Traversal.Worklist](../Algorithms/Structures/Traversal/Worklist.lean) | `Algebraic.Stack.visit_spec` | Run a worklist from a contiguous stack with the cost of loading each record included. |
| [Computation.RAM.Iterations](../Computation/RAM/Iterations.lean) | `Clock.Iterations.check`, `Clock.Checked.finish` | Derive time and peak storage for an assembled loop from a trace with a fixed set of persistent cells. |
| [Computation.RAM.Prefix](../Computation/RAM/Prefix.lean) | `Registers.invokeWithin` | Call a smaller routine in the first registers, preserving all caller registers above them. |
| [Computation.Record.Header](../Computation/Record/Header.lean) | `Algebraic.Header.load_spec` | Load a fixed register header after variable-length input data, restoring the first cell. |
| [Computation.Record.Pop](../Computation/Record/Pop.lean) | `Algebraic.Record.pop_spec` | Restore a mixed record from the stack in two instructions per field, including pointer updates. |
| [Computation.Record.WithSaved](../Computation/Record/WithSaved.lean) | `Algebraic.Record.withSaved_spec`, `Algebraic.Record.withSavedAt_spec` | Save selected registers in a stack frame and restore them after a measured subroutine. |
| [Computation.Program.Unwind](../Computation/Program/Unwind.lean) | `Unwind.Trace.execute` | Compile a recursive descent and return into two loops, with separate checks for the successful and rejecting guards. |
| [Computation.Program.Worklist](../Computation/Program/Worklist.lean) | `Worklist.execute` | Bound a stack loop from the charges for the items it visits, including guard costs. |
| [Computation.Algebraic.Play](../Computation/Algebraic/Play.lean) | `Algebraic.play_spec` | Keep the countdown in an extra register while iterating a checked routine along a tape. |
| [Computation.Algebraic.Literal](../Computation/Algebraic/Literal.lean) | `Algebraic.exec_rational` | Load any rational literal in a characteristic-zero field. |
| [Computation.Algebraic.Routine](../Computation/Algebraic/Routine.lean) | `Routine.andThen`, `Routine.via`, `Routine.run`, `Routine.work` | For compatible representations, add costs on successive values. Charge adapters separately. One final halt. |
| [Computation.RAM.Loop](../Computation/RAM/Loop.lean) | `Realizes.loop`, `Realizes.foldRange` | Supply invariant and step contract. Charge actual step prices, tests and back jumps. |
| [Computation.RAM.FoldList](../Computation/RAM/FoldList.lean) | `foldList` | Run a left fold with a suffix invariant for inputs spread across multiple streams. |
| [Computation.RAM.PlayIndexed](../Computation/RAM/PlayIndexed.lean) | `playIndexed` | Iterate an adaptive process over a fixed tape with a program-specific guard and counter. |
| [Computation.RAM.Recursion](../Computation/RAM/Recursion.lean) | `Realizes.tailRec` | Strict rank decrease, block budget sums step+2 then adds 2 for exit. |
| [Computation.IntegerSearch.FieldBits](../Computation/IntegerSearch/FieldBits.lean) | `Algebraic.fieldBits_spec`, `bitWidth_eq_clog` | Return the positive bit width of a nonnegative field element rounded upward. |
| [Computation.IntegerSearch.FieldLog](../Computation/IntegerSearch/FieldLog.lean) | `Algebraic.fieldClog_spec` | Count doublings to a field threshold. Only the exponent must fit a word. |
| [Computation.IntegerSearch.Rounded](../Computation/IntegerSearch/Rounded.lean) | `Algebraic.IntegerSearch.ceil_spec`, `Algebraic.IntegerSearch.sqrt_spec` | Natural ceiling or integer square root of a natural input. Exact block costs `ceilCost` and `sqrtCost` logarithmic in the result plus two. |
| [Algorithms.Numerics.Denominator.Work](../Algorithms/Numerics/Denominator/Work.lean) | `Algebraic.Denominator.work` | Reduced denominator from one rational cell. O((b+1)²) for b=⌈log₂ max(⌈abs(x)⌉,den(x))⌉. |
| [Computation.Random.Online.Expectation](../Computation/Random/Online/Expectation.lean) | `Online.Contract`, `Online.expected`, `Online.AverageTime.expected` | [Clocked execution and limiting costs](EXACT_RANDOMNESS.md#clocked-execution) with independent random requests. |
| [Computation.Random.Online.Event](../Computation/Random/Online/Event.lean) | `Online.Contract.event`, `Online.Contract.coins` | Transfer a success predicate through the deadline, counting missing output as failure. |
| [Computation.Random.Online.Bound](../Computation/Random/Online/Bound.lean) | `Online.Bound.deadline` | Show that deterministic work counts against the deadline without adding failure mass. |
| [Computation.Random.Online.Buffer](../Computation/Random/Online/Buffer.lean) | `Online.Bound.batch`, `Online.Buffer.fill_spec`, `Online.Buffer.contract` | Draw a table directly in algebraic RAM. The continuation sees the table and the caller’s other memory. |
| [Computation.Random.Online.Prefill](../Computation/Random/Online/Prefill.lean) | `Online.Contract.prepend`, `Online.Buffer.after_contract` | Run deterministic setup before filling a random table. Charge its time without adding queries. |
| [Computation.Random.Online.Extend](../Computation/Random/Online/Extend.lean) | `Online.Flat.Block.finish`, `Online.Flat.Placed.extend` | Charge a return and halt or extend the run with a continuation and account for prefix failure and timeout. |
| [Computation.Random.Online.WordTable](../Computation/Random/Online/WordTable.lean) | `Online.WordTable.generate_spec` | Pack fair bits directly into an array of independent words. |
| [Computation.Random.Online.Tape](../Computation/Random/Online/Tape.lean) | `Online.Bound.tape` | Run state-dependent random draws under a common deadline. |
| [Computation.Algebraic.Spill.Slice](../Computation/Algebraic/Spill/Slice.lean) | `Algebraic.Spill.runAt_spec` | Invoke a private subroutine whose outputs stay at known offsets. |
| [Computation.Algebraic.FirstHit](../Computation/Algebraic/FirstHit.lean) | `Algebraic.scanUntil` | Stop at the first hit and certify failure of every earlier test. |
| [Computation.Algebraic.CopyAt](../Computation/Algebraic/CopyAt.lean) | `Algebraic.copyAt_spec` | Copy admissible cells between fixed addresses with a frame around the destination. |
| [Computation.Random.Online.Pipeline](../Computation/Random/Online/Pipeline.lean) | `Online.Buffer.pipeline_coins` | Run a deterministic continuation after sampling. Bound the deadline on successful tapes and queries on all tapes. |
| [Computation.Random.Online.View](../Computation/Random/Online/View.lean) | `Online.Buffer.Input.lift`, `Online.Buffer.Prefix.restrict` | Use the same sample buffer through an injective register renaming. |
| [Computation.Random.Online.Weighted.Cost](../Computation/Random/Online/Weighted/Cost.lean) | `Online.Weighted.contract`, `Online.Weighted.probability` | Exact weighted choice from a cumulative array, with variable consumption and a finite deadline bound. |
| [Computation.Random.Sampling.SharedTape](../Computation/Random/Sampling/SharedTape.lean) | `Tape.supply`, `Tape.delivered` | Starting with zero register and length k at address zero, produce k shared fair bits in 6k+7. |
| [Computation.Random.Sampling.Words.Client](../Computation/Random/Sampling/Words/Client.lean) | `Words.Client.verify`, `Words.Client.event` | [Randomized RAM guide](DISCRETE_RANDOMNESS.md). Packed source, clocked program, joint failure, mean time and query count. |
| [Computation.Random.Sampling.Words.Layout](../Computation/Random/Sampling/Words/Layout.lean) | `Words.Layout.rows`, `Words.Layout.coins` | Uniform row-major tables and nested arrays of fair bits from the verified word source. |
| [Computation.Random.Sampling.Prefix](../Computation/Random/Sampling/Prefix.lean) | `Adaptive.law`, `Random.Partition.draw_exact`, `Random.Partition.expected_queries` | Adaptive sampling with an actual query counter. |
| [Computation.Random.Sampling.Weighted.Law](../Computation/Random/Sampling/Weighted/Law.lean) | `Weighted.runs`, `Weighted.exhaustion`, `Weighted.exact_law` | Weighted sampling from generated words with explicit exhaustion. |
| [Computation.Memory.Peak](../Computation/Memory/Peak.lean) | `Clock.loop`, `Clock.Local.finish` | Peak storage in assembled programs, including temporary writes. |
| [Computation.Memory.Scratch](../Computation/Memory/Scratch.lean) | `Frame.saved`, `Frame.registers`, `Frame.scratch` | Verify the write set for registers. Use the scratch rule when the block must also preserve memory. |
| [Computation.Memory.Protected](../Computation/Memory/Protected.lean) | `Frame.savedList` | Check that a block preserves a list of registers across branches, loops and stores. |
| [Computation.Random.Sampling.Law](../Computation/Random/Sampling/Law.lean) | `Sampler.realization`, `Sampler.failure_bound`, `Sampler.expected_time` | Positive range and enough uniform bits for k attempts. Failure ≤ 2⁻ᵏ. Expected consumer budget ≤ 36+18·width(n). [Examples](../Tests/Foundations/Sampling.lean). |

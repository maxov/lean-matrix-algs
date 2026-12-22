> Historical snapshot of the [previous tree](https://github.com/maxov/lean-matrix-algs/tree/4409e45e2195b0afd468d183dabf687f663388e4). See the current [reading guide](../NAVIGATION.md).

# Frontier migration from `49da1e9`

For the current imports and API names, see the [navigation migration guide](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/docs/MIGRATION.md). This ledger records the earlier implementation work.

The baseline has 449 Lean files and 54,208 lines. Direct imports and their transitive closure were checked for every file. 246 files reach `RealRAM.Machine`, counting roots and tests. The unmodified build passed with Lean 4.37.0 and Frontier `552d1a36`. See [the final comparison](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/COMPARISON.md) for the resulting 963 files, cost changes, original assumptions, limits of the research theorems and kernel replay results.

## Work and acceptance criteria

- [x] 7a · GenericRAM relational composition, branching and Frontier uniform search and function complexity.
- [x] 7b · Counted, variable, early-exit and amortized loops with Frontier execution potentials and folds.
- [x] 7c · Recover scratch allocation, read dependence, write confinement, reuse and framing on one tagged store.
- [x] 8a · Verify vector primitives, extrema, tabulate, scatter and gather, including overlap and zero length. Retire duplicate agreement proofs.
- [x] 8b · COO arrays, duplicate-safe sparse product, diagonal, view and physical transpose in MatrixAlgorithms.
- [x] 8c · Dense operations, transpose, trace, products and both bilinear bounds including setup, output and halt.
- [x] 8d · Compose operators, reuse prepared data, preserve shared-call budgets and preconditioned Richardson error and time.
- [x] 8e · Preserve factor identities. Verify forward and backward passes with persistent factor data.
- [x] 9a · Recover incidence, transpose, degree, Laplacian, flow and score functions with graph storage and framing.
- [x] 9b · Prove smoothing and refinement with their existing hypotheses, geometric error and total work.
- [x] 9c · Preserve tournament permutation and median arguments. Verify sorting, threshold sweeps, copying and scoring.
- [x] 9d · Separate ordered-field reduction and executable inversion. Verify checked pivots, inverse, solve and Gram rank test.
- [x] 9e · Keep walk, current and escape proofs independent. Verify electrical setup, solve and readout with cubic bound.
- [x] 9f · Verify Schur construction and deterministic sparse queries. Preserve consistency, singular and grounded cases.
- [x] 10a · Use Frontier sampling and probability, account for bits, rejection, amplification, supplied tapes and per-path costs.
- [x] 10b · Verify Freivalds trials, one-sided error, repetition, matrix calls and tape consumption.
- [x] 10c · Implement weighted sampling, quantile search and pivot pool. Preserve exact ticket laws and batch moments.
- [x] 10d · Verify append-only incidence builder, stale entries, tape law, measured cap and expected work.
- [x] 10e · Preserve stopped matrix concentration, spectral and directional risks. Connect path budgets to native trials.
- [x] 10f · Implement exact parallel-edge sparsification under the baseline edge-cap and energy contract.
- [x] 11a · UniformCut list marking, scoring, sparse writes and sweeps on GraphAlgorithms. Preserve reference assumptions.
- [x] 11b · UniformCut deterministic exact, shifted and dominant solve theorems from native solvers.
- [x] 11c · UniformCut checked residual, sampled solver, near-linear expectation, tail and paper-specific bounds.
- [x] 11d · Keep independent uniform-cut mathematics. Connect schedules, tapes and operation counts to verified calls with explicit routing hypotheses.
- [x] 11e · Keep nonuniform gap and rounding mathematics. Replace banked graph certificate, verify rational computation and finite randomness.
- [x] 11f · Implement the discrepancy trajectory acceptance test, including both outcomes and equality.
- [x] 11g · Use independent elimination mathematics and native Gram and solve bounds for row selection, projection and interpolation.
- [x] 11h · Keep analytic signing and rationality proofs. Recover machine bounds for search, branch selection and rounding from counts.
- [x] 12a · Use algebraic RAM over rationals. Preserve cast agreement, exceptional division behavior and width constraints.
- [x] 12b · Evaluate specialized fraction, signed streaming, two-tick tape and wire guarantees against CSLib. Retain only uncovered results with proofs independent of the banked machine.
- [x] 12c · Delete interpreter, compiler, flat stack, tape simulation, banked roots and obsolete smoke tests after recovery of client guarantees.
- [x] 12d · Update roots, docs, examples and final comparison. Run full build, axiom audit and seven kernel replays, commit and push.

## Source decisions

* Frontier `Program.Structured` has `ExecWithin.loop_potential_state` and branch costs of one or two. Use those rules and `Program.WP` with `GenericRAM.Structured`. The corresponding WordRAM realization rules in `Basic`, `ForRangeFold`, `While` and `RWConfined` specialize to word memory and client histories. Reuse their proof ideas on actual GenericRAM states. The algebraic RAM checks words and can fault on division by zero. Account for guards explicitly.
* `GenericRAM.Function` already gives uniform search and function bounds with a nonempty width domain. Require concrete input construction, output slices and paid conversion code. Use `GenericRAM.Algebraic.real` for exact reals. A banked flat assembly certificate does not imply execution on this machine.
* `WordRAM.Randomized.Defs` uses `ProbComp` and charges uniform bounded draws. The algebraic instruction set has no random opcode. Separate acquisition, representation and reads of supplied bits. The sampled solver uses exact real tickets, so a finite-bit generation claim needs a separate proof.
* CSLib `MultiTape.Configuration` provides a read-only input and write-only output plus work tapes. `GenericRAM.Simulation.Turing` prices a fixed finite RAM step with scalar certificates. Neither result directly supplies the existing signed streaming dot bound, the two synchronous ticks per transition, or the wire compiler's unary table scan log. The [bit library](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/BitComplexity/README.md) proves those results on CSLib machines, with explicit input and output conventions. Fraction height growth remains a separate arithmetic theorem.

## File ledger

Every baseline Lean module appears once below. The section number specifies the destination or retirement condition above. A dagger marks a transitive dependency on the original interpreter. A check records that the baseline item was reviewed and its guarantees recovered or the machine-specific item retired. The links under each heading give the destination. Pure research arguments remain in their original libraries. Names after the dash are sample declarations for tracing proofs through changes.

### Existing Frontier code and independent specifications to keep

- [x] `GraphAlgorithms.Balance` — `tally`, `tally_spec`
- [x] `GraphAlgorithms.Basic` — `seminorm_sq`, `degree`
- [x] `GraphAlgorithms.Checks` — `large`, `tie`
- [x] `GraphAlgorithms.Cut` — `score`, `Instance`
- [x] `GraphAlgorithms.CutScore` — `scoreSize`, `score_work`
- [x] `GraphAlgorithms.Energy` — `injective`, `capacity_work`
- [x] `GraphAlgorithms.Scan` — `Header`, `program`
- [x] `GraphAlgorithms.SimpleGraph` — `lap_eq`, `simple_lap`
- [x] `MatrixAlgorithms.Basic` — `vector_result`, `work`
- [x] `MatrixAlgorithms.Convergence` — `Contract`, `convergence`
- [x] `MatrixAlgorithms.Dense` — `Loop`, `mv_spec`
- [x] `MatrixAlgorithms.DenseChecks` — `noRows`, `noCols`
- [x] `MatrixAlgorithms.DenseInput` — `length`, `unpack`
- [x] `MatrixAlgorithms.DenseWork` — `mv_run`, `mv_work`
- [x] `MatrixAlgorithms.Dot` — `Inv`, `dot_spec`
- [x] `MatrixAlgorithms.RichardsonChecks` — `zero_steps`, `small`
- [x] `MatrixAlgorithms.RichardsonInput` — `setup`, `setup_spec`
- [x] `MatrixAlgorithms.RichardsonStep` — `stepCost`, `step_spec`
- [x] `MatrixAlgorithms.RichardsonWork` — `Scheduled`, `solve_work`
- [x] `MatrixAlgorithms.Sparse` — `swap`, `matrix_swap`
- [x] `MatrixAlgorithms.Types` — `Vec`, `Vector.PairInput`
- [x] `MatrixAlgorithms.Update` — `update`, `update_spec`
- [x] `MatrixAlgorithms.Vector` — `subFrom_spec`, `scale_spec`
- [x] `MatrixAlgorithms.VectorChecks` — `emptyScale`, `emptyPairEntry`
- [x] `MatrixAlgorithms.VectorInput` — `pair_start`, `scale_start`
- [x] `MatrixAlgorithms.VectorWork` — `scale_work`, `dot_work`
- [x] `RAMLib.Algebraic.Arithmetic` — `exec_mul`, `exec_div`
- [x] `RAMLib.Algebraic.Array` — `exec_loadFieldAt`, `exec_storeFieldAt`
- [x] `RAMLib.Algebraic.Function` — `storeScalar`, `Realizes.executesSlice`
- [x] `RAMLib.Algebraic.Scan` — `scan`, `iterate`
- [x] `RAMLib.GenericRAM.Composition` — `comp`, `compFrame`
- [x] `RAMLib.GenericRAM.Frame` — `mem_eq`, `of_no_store`
- [x] `RAMLib.GenericRAM.Realization` — `view`, `executes`
- [x] `RAMLib.Regression` — `both`, `start`

### 7a

[GenericRAM.Composition](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/GenericRAM/Composition.lean) and [uniform complexity](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/Algebraic/Function.lean) replace the local existential wrappers. The abstract problem declarations had no implementations to port.

- [x] `RealRAM.Complexity` † — `ComputableInSoftO`, `ComputableInO.soft`
- [x] `RealRAM.Interfaces` † — `linearSolve`, `topVector`
- [x] `RealRAM.Realization` † — `iterate`, `iterateWithin`

### 7b

[Generic loops](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/GenericRAM/Loop.lean), [scans](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/Algebraic/Scan.lean) and [recurrences](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/GenericRAM/Bounds.lean) recover the bounds directly on Frontier.

- [x] `RealRAM.Countdown` † — `Hoare.countdown`
- [x] `RealRAM.Rules` † — `Hoare.amortized_loop`, `divide_bound`

### 7c

Use [frames](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/GenericRAM/Frame.lean), [scratch](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/GenericRAM/Scratch.lean), [footprints](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/GenericRAM/Footprint.lean) and [persistent queries](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Operator/Service.lean) on one tagged store.

- [x] `RealRAM.Frames` † — `Code.writes`, `Code.frame`
- [x] `RealRAM.Layouts` † — `pairLayout`, `ScalarFrame.frame`
- [x] `RealRAM.ReadFootprint` † — `SameRun`, `Code.reads_sound`
- [x] `RealRAM.Reusable` † — `Reusable`, `repeated`
- [x] `RealRAM.Touches` † — `touches`, `untouched`

### 8a

[Composition and exact time](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Vector/Composition.lean), [pointwise operations](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Vector/Pointwise.lean), [extrema](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Vector/Extrema.lean) and [indexed programs](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Indexed/GatherScatter.lean) supersede the second vector library.

- [x] `MatrixAlgorithms.Banked.Agreement` † — `Dot.frontier_work`, `VectorAdd.frontier_work`
- [x] `MatrixAlgorithms.Banked.Dot` † — `algorithm`, `square`
- [x] `MatrixAlgorithms.Banked.Examples` † — `dot_linear`, `squared_sum`
- [x] `MatrixAlgorithms.Banked.Extrema` † — `maximum_spec`, `minimum_spec`
- [x] `MatrixAlgorithms.Banked.Movement` † — `project`, `sum`
- [x] `MatrixAlgorithms.Banked.Regression` † — `duplicates`, `duplicateResult`
- [x] `MatrixAlgorithms.Banked.Vector` † — `inner_spec`, `squared_spec`
- [x] `MatrixAlgorithms.Banked.VectorAdd` † — `twiceComputable`, `preserves`
- [x] `RealRAM.Kernels` † — `scatterCost`, `scatter_spec`

### 8b

[COO multiplication](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/COO/MulVec.lean), [diagonal multiplication](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Vector/Arithmetic.lean) and [physical transpose](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/COO/Transpose.lean) preserve duplicate entries.

- [x] `MatrixAlgorithms.Banked.Sparse` † — `mul_spec`, `diagonal_spec`
- [x] `MatrixAlgorithms.Banked.Transpose` † — `transposeCopy`, `transpose_copy`

### 8c

[Dense algorithms](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/README.md#row-major-matrices) and [bilinear calls](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Operator/Bilinear.lean) now include the assembled implementation.

- [x] `MatrixAlgorithms.Banked.Bilinear` † — `sparseAlgorithm`, `sparse_linear`
- [x] `MatrixAlgorithms.Banked.Dense` † — `mmTerm`, `mul_spec`
- [x] `MatrixAlgorithms.Banked.DenseBilinear` † — `denseAlgorithm`, `dense_linear`
- [x] `MatrixAlgorithms.Banked.FlatBilinear` † — `dense_flat`, `sparse_flat`

### 8d

[Operators](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Operator/Basic.lean), [shared products](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Operator/Shared.lean) and [Richardson](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/LinearSolvers/Preconditioned/Work.lean) retain the map, call history and reachable-state prices.

- [x] `MatrixAlgorithms.Banked.CallTrace` † — `schedule`, `once`
- [x] `MatrixAlgorithms.Banked.Clients` † — `dense_bound`, `sparse_bound`
- [x] `MatrixAlgorithms.Banked.Combinators` † — `foldLeft`, `copy`
- [x] `MatrixAlgorithms.Banked.Operator` † — `bilinear`, `compose`
- [x] `MatrixAlgorithms.Banked.OperatorService` † — `twice`, `twoQueries`
- [x] `MatrixAlgorithms.Banked.Richardson` † — `budget`, `envelope`
- [x] `MatrixAlgorithms.Banked.RichardsonFlat` † — `denseFlat`, `sparseFlat`
- [x] `MatrixAlgorithms.Banked.RichardsonProof` † — `denseWithin`, `sparseWithin`
- [x] `MatrixAlgorithms.Banked.Shared` † — `sameBudget`, `both`

### 8e

[Factor mathematics](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Matrix/Factor/Basic.lean) is separate from [passes](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/LinearSolvers/Factor/Pass.lean) and [iteration](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/LinearSolvers/Factor/Work.lean).

- [x] `GraphAlgorithms.Banked.FactorPass` † — `correctionTime`, `correction_spec`
- [x] `GraphAlgorithms.Banked.SparseFactor` † — `degree_energy`, `local_good`

### 9a

[Graph identities](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Core/Basic.lean), [incidence](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Edges/Incidence.lean), [Laplacian](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Edges/Laplacian.lean) and [cut calls](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Cut/Call.lean) replace the banked graph. [Compression](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Coalesce/Work.lean) instantiates the former sparsification contract.

- [x] `GraphAlgorithms.Banked.Cut` †
- [x] `GraphAlgorithms.Banked.CutEval` † — `score_time`, `score_linear`
- [x] `GraphAlgorithms.Banked.Examples` † — `iterations_O`, `energy_of_sum`
- [x] `GraphAlgorithms.Banked.Graph` † — `flowEnergy_spec`, `GraphAlgorithms.Graph.Stored.unique`
- [x] `GraphAlgorithms.Banked.Interfaces` † — `laplacianSolve`, `sparsify`
- [x] `GraphAlgorithms.Banked.SimpleGraph` † — `simple_spec`

### 9b

[Smoothing](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Smoothing/Work.lean) and [refinement](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Solver/Work.lean) retain the geometric estimates and include setup.

- [x] `GraphAlgorithms.Banked.PhaseOneChecks` † — `one_step_ram`, `empty_setup`
- [x] `GraphAlgorithms.Banked.Refinement` † — `refinement`, `runtime`
- [x] `GraphAlgorithms.Banked.Smoothing` † — `converges`, `program_error`
- [x] `GraphAlgorithms.Banked.SmoothingRAM` † — `computes`, `linear`

### 9c

[Sorting](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Order/Sort.lean), [threshold selection and scoring](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sweep/Work.lean) cover both signs and tied keys.

- [x] `GraphAlgorithms.Banked.Sweep` † — `scan_spec`, `scan_linear`
- [x] `GraphAlgorithms.Banked.SweepDiff` † — `difference`, `difference_spec`
- [x] `GraphAlgorithms.Banked.SweepMedian` † — `median_at`, `Gap.threshold`
- [x] `GraphAlgorithms.Banked.SweepOrder` † — `Gap.candidate`, `best_of_min`
- [x] `GraphAlgorithms.Banked.SweepPrefix` † — `Costs`, `fill_spec`
- [x] `GraphAlgorithms.Banked.SweepScore` † — `scored_spec`, `scored_bound`
- [x] `GraphAlgorithms.Banked.SweepSelect` † — `selectGap`, `select_spec`
- [x] `GraphAlgorithms.Banked.SweepSort` † — `time_bound`, `growth`
- [x] `RealRAM.Sort` † — `sort_spec`, `sort_bound`
- [x] `RealRAM.Tournament` † — `Prefix.extend`, `Prefix.permutation`
- [x] `RealRAM.TournamentRAM` † — `Built`, `build_spec`
- [x] `RealRAM.TournamentRepair` † — `SortedPrefix`, `repair_spec`

### 9d

[Gauss–Jordan](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Matrix/Elimination/GaussJordan.lean) is machine-independent. [Inversion](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Elimination/Inverse.lean), [solving](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Elimination/SolveWork.lean) and [rank testing](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Elimination/Gram.lean) have assembled bounds.

- [x] `MatrixAlgorithms.Banked.Cubic` † — `inverse_cubic`, `solve_cubic`
- [x] `MatrixAlgorithms.Banked.Elimination` † — `Reduced.isUnit`, `finish`
- [x] `MatrixAlgorithms.Banked.GaussJordan` † — `gaussJordan_map_mul`, `solve_cast`
- [x] `MatrixAlgorithms.Banked.Inverse` † — `solve_polynomial`, `cubic_bound`
- [x] `MatrixAlgorithms.Banked.Regularity` † — `gramTime`, `gramCheck_spec`

### 9e

[Walk analysis](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Electrical/Walk.lean) and [electrical responses](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Electrical/Work.lean) separate the proof from the measured readout.

- [x] `GraphAlgorithms.Banked.Electrical` †
- [x] `GraphAlgorithms.Banked.ElectricalBase` † — `preserves_nonneg`, `nonneg`
- [x] `GraphAlgorithms.Banked.ElectricalComplexity` † — `solver_bound`, `dense_bound`
- [x] `GraphAlgorithms.Banked.ElectricalCut` † — `balance_le`, `fast_outflow`
- [x] `GraphAlgorithms.Banked.ElectricalDense` † — `dense_response_cost`, `dense_spec`
- [x] `GraphAlgorithms.Banked.ElectricalLoad` † — `cut_distance_eq`, `load_formula`
- [x] `GraphAlgorithms.Banked.ElectricalMatrix` † — `cost`, `build_spec`
- [x] `GraphAlgorithms.Banked.ElectricalPath` † — `path_program`, `path_dense`
- [x] `GraphAlgorithms.Banked.ElectricalRAM` † — `program_spec`, `response_cost`
- [x] `GraphAlgorithms.Banked.ElectricalWalk` † — `endpoint_law`, `eventual_stop`
- [x] `GraphAlgorithms.Banked.Overlap` † — `third_sweep`, `overlap`
- [x] `GraphAlgorithms.Banked.PathLoads` † — `path_load_one`, `path_load_mean`

### 9f

[Exact factors](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Schur/ExactFactor.lean), [construction](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Schur/Machine/Work.lean) and [reusable queries](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Refinement/SparseQuery.lean) retain the positive and singular cases.

- [x] `GraphAlgorithms.Banked.ExactFactor` † — `solve`, `query`
- [x] `GraphAlgorithms.Banked.Pivot` † — `pivot_spec`, `pivot_energy`
- [x] `GraphAlgorithms.Banked.RawQuery` † — `body_cost`, `raw_query`
- [x] `GraphAlgorithms.Banked.Schur` † — `separate_network`, `separate_strict`
- [x] `GraphAlgorithms.Banked.SchurBuild` † — `compile`, `compile_spec`
- [x] `GraphAlgorithms.Banked.SchurEmit` † — `column`, `column_spec`
- [x] `GraphAlgorithms.Banked.SchurError` † — `Trace.good`, `Trace.preconditioner`
- [x] `GraphAlgorithms.Banked.SchurGraph` † — `lap_of_zero_shift`, `graph_after_pivot`
- [x] `GraphAlgorithms.Banked.SchurGround` † — `restrict_trace`, `grounded_preconditioner`
- [x] `GraphAlgorithms.Banked.SchurUpdate` † — `order`, `all_spec`
- [x] `GraphAlgorithms.Banked.SparseSolve` † — `standalone_spec`, `growth`

### 10a

[Conditional laws](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Foundations/Probability/Conditional.lean), [bit supply](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/Sampling/Tape.lean) and [capped sampling](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/Sampling/Law.lean) use Frontier randomness and explicit tape reads.

- [x] `RealRAM.Amplification` † — `amplify`, `reuse_counterexample`
- [x] `RealRAM.RandomChecks` † — `time`, `zeroTrials`
- [x] `RealRAM.RandomCode` † — `RandomizedAlgorithm`, `joint`
- [x] `RealRAM.RandomTree` † — `prob`, `union_bound`
- [x] `RealRAM.SampleBounds` † — `expectedBits`, `expectedTime`
- [x] `RealRAM.SampleDraw` † — `expense`, `attempt_pay`
- [x] `RealRAM.SampleLaw` † — `average`, `attempts_mean`
- [x] `RealRAM.SamplePaths` † — `cap`, `paths`
- [x] `RealRAM.SampleSetup` † — `doubling`, `prepared`
- [x] `RealRAM.Sampler` † — `reached`, `algorithm`

### 10b

[Freivalds](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/MatrixKernels/Freivalds/Law.lean) relates the answer, early stopping, consumed prefix and one-sided error.

- [x] `MatrixAlgorithms.Banked.Freivalds` † — `rounds_sound`, `sound`
- [x] `MatrixAlgorithms.Banked.FreivaldsMath` † — `separates`, `one_sided`
- [x] `MatrixAlgorithms.Banked.FreivaldsTrial` † — `compareRows`, `comparison`

### 10c

[Pivot draws](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Elimination/PivotDraw.lean), [weighted pairs](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Quantile/Law.lean) and [clique batches](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Clique/BatchRun.lean) realize the original ticket laws.

- [x] `GraphAlgorithms.Banked.CliqueBatch` † — `batch_mean`, `update_mean`
- [x] `GraphAlgorithms.Banked.CliqueRAM` † — `measured_batch`, `near_linear`
- [x] `GraphAlgorithms.Banked.CliqueSample` † — `unbiased`, `sample_le`
- [x] `GraphAlgorithms.Banked.Multiedges` † — `listed`, `star_energy`
- [x] `GraphAlgorithms.Banked.PivotPool` † — `measured`, `law`
- [x] `GraphAlgorithms.Banked.PivotRank` † — `go_spec`, `rank_spec`
- [x] `GraphAlgorithms.Banked.Quantile` † — `inputs`, `outputs`
- [x] `GraphAlgorithms.Banked.QuantileLaw` † — `event_eq`, `law`
- [x] `GraphAlgorithms.Banked.QuantileRAM` † — `algorithm`, `complexity`
- [x] `GraphAlgorithms.Banked.QuantileScan` † — `Table`, `scan_spec`
- [x] `GraphAlgorithms.Banked.QuantileSearch` † — `half`, `search_spec`
- [x] `GraphAlgorithms.Banked.SchurClique` † — `replace_star`, `sampled_schur`

### 10d

[Row updates](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Incidence/Rows/Step.lean), [factor construction](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Builder.lean) and [expected execution](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Measured.lean) include stale entries and tape loading.

- [x] `GraphAlgorithms.Banked.Incidence` † — `Rows.frame`, `Marked.frame`
- [x] `GraphAlgorithms.Banked.IncidenceAlgorithm` † — `implementation`, `within`
- [x] `GraphAlgorithms.Banked.IncidenceAppend` † — `scatter`, `scatter_spec`
- [x] `GraphAlgorithms.Banked.IncidenceBins` † — `slot_prepend`, `pairs_prepend`
- [x] `GraphAlgorithms.Banked.IncidenceBuilder` † — `builder_spec`, `Packed.good`
- [x] `GraphAlgorithms.Banked.IncidenceChecks` † — `empty`, `three_vertices`
- [x] `GraphAlgorithms.Banked.IncidenceColumn` † — `raw_action`, `transpose_action`
- [x] `GraphAlgorithms.Banked.IncidenceEmit` † — `emitOps_spec`, `output_spec`
- [x] `GraphAlgorithms.Banked.IncidenceGround` † — `insertEdge_spec`, `populate_spec`
- [x] `GraphAlgorithms.Banked.IncidenceInit` † — `load_spec`, `build_spec`
- [x] `GraphAlgorithms.Banked.IncidenceInput` † — `encode_spec`, `outcome_path`
- [x] `GraphAlgorithms.Banked.IncidenceLaw` † — `erase_pool`, `average_le`
- [x] `GraphAlgorithms.Banked.IncidenceLoop` † — `repeated`, `loop_spec`
- [x] `GraphAlgorithms.Banked.IncidenceMeasured` † — `measured_steps`, `measured_cap`
- [x] `GraphAlgorithms.Banked.IncidenceRound` † — `Header.before`, `body_spec`
- [x] `GraphAlgorithms.Banked.IncidenceScan` † — `visit_spec`, `read_spec`
- [x] `GraphAlgorithms.Banked.IncidenceStart` † — `seed_spec`, `init_spec`
- [x] `GraphAlgorithms.Banked.IncidenceStep` † — `finish_batch`, `advance_spec`
- [x] `GraphAlgorithms.Banked.IncidenceTape` † — `updateRow`, `updateRow_spec`
- [x] `GraphAlgorithms.Banked.IncidenceWork` † — `expected_budget`, `budget_cap`
- [x] `GraphAlgorithms.Banked.SamplingChecks` † — `empty_batch`, `isolate_mass`
- [x] `GraphAlgorithms.Banked.SamplingWork` † — `expected_charge`, `cap`

### 10e

[Second moments](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/EliminationVariance.lean), [exponential barrier](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Concentration/StoppedElimination.lean) and [draw tails](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Graph/Elimination/DrawTail.lean) imply [stored factor quality](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/GraphAlgorithms/Sampled/Certified.lean) and [joint trial bounds](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/NearLinearTrial.lean).

- [x] `GraphAlgorithms.Banked.BatchExponential` † — `resample`, `batch_mgf`
- [x] `GraphAlgorithms.Banked.BatchVariance` † — `centered_square`, `variance`
- [x] `GraphAlgorithms.Banked.CertifiedTrial` † — `built_of_accurate`, `builder_failure`
- [x] `GraphAlgorithms.Banked.DirectionalTrial` † — `directional_failure`, `directional_trial`
- [x] `GraphAlgorithms.Banked.DrawTail` † — `drawLimit`, `draws_tail`
- [x] `GraphAlgorithms.Banked.EdgeExponential` † — `drift`, `edge_mgf`
- [x] `GraphAlgorithms.Banked.EliminationVariance` † — `risk`, `spectral_failure`
- [x] `GraphAlgorithms.Banked.EliminationWork` † — `affine`, `expected_batches`
- [x] `GraphAlgorithms.Banked.EnergyCoordinates` † — `quad_bound`, `small_of_potential`
- [x] `GraphAlgorithms.Banked.ExponentialBarrier` † — `barrier_bad`, `barrier_step`
- [x] `GraphAlgorithms.Banked.FillMatrix` † — `fill_bound`, `comp_delta`
- [x] `GraphAlgorithms.Banked.Leverage` † — `Bounded.draw`, `Bounded.update`
- [x] `GraphAlgorithms.Banked.LogarithmicSplit` † — `log_spectral`, `log_builder`
- [x] `GraphAlgorithms.Banked.MatrixVariance` † — `pivot_reserve`, `next_reserve`
- [x] `GraphAlgorithms.Banked.PivotExponential` † — `pivot_mgf`, `uniform_mgf`
- [x] `GraphAlgorithms.Banked.PivotMoment` † — `graph_form`, `form_variance`
- [x] `GraphAlgorithms.Banked.RandomElimination` † — `expected`, `expected_setup`
- [x] `GraphAlgorithms.Banked.SampledFactor` † — `Valid.completed`, `Path.factor`
- [x] `GraphAlgorithms.Banked.SampledPivot` † — `start`, `Valid.next`
- [x] `GraphAlgorithms.Banked.StoppedElimination` † — `tailBound`, `spectral_tail`
- [x] `GraphAlgorithms.Banked.TraceBudget` † — `mass_update`, `mass_batch`
- [x] `GraphAlgorithms.Banked.TraceExponential` † — `rows`, `local_bound`
- [x] `GraphAlgorithms.Banked.TraceStep` † — `phi_zero`, `detects`

### 11a

[Scoring](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Score/List.lean), [sweep](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Sweep/Work.lean) and [reference output](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Reference/Policy.lean) use the verified graph programs.

- [x] `UniformCut.Checks` † — `path_list`, `parallel_value`
- [x] `UniformCut.CutEval` † — `evaluate_spec`
- [x] `UniformCut.Electrical` † — `rateGraph`, `load_formula`
- [x] `UniformCut.ListScore` † — `scoreList`, `scoreList_spec`
- [x] `UniformCut.Reference` † — `answer`, `reference`
- [x] `UniformCut.SparseTests` † — `writes_eq`, `writes_bound`
- [x] `UniformCut.SweepRAM` † — `scan_halves`, `sweep_halves`

### 11b

[Dense](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/Dense.lean), [exact Schur](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/Exact.lean) and [sparse](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/Sparse.lean) solvers use the shared matrix and graph libraries.

- [x] `UniformCut.DenseSolve` † — `solve`, `solve_spec`
- [x] `UniformCut.ExactChecks` † — `singular`, `empty`
- [x] `UniformCut.ExactElimination` † — `sdd_solve`, `cubic`
- [x] `UniformCut.SparseChecks` † — `chain_good`, `supplied_chain`
- [x] `UniformCut.SparseSolve` † — `sparse_precision`, `dominant_solve`

### 11c

[Checked results](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/CheckedAlgorithm.lean), [expected work](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/NearLinearWork.lean) and [rate and walk bounds](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Solver/PaperSolve.lean) include actual trial execution.

- [x] `UniformCut.CheckResidual` † — `Pass`, `check_spec`
- [x] `UniformCut.CheckedAlgorithm` † — `checkedImplementation`, `checked_within`
- [x] `UniformCut.CheckedTrial` † — `checked_of_solves`, `checked_trial`
- [x] `UniformCut.NearLinearChecks` † — `large_split`, `empty_limits`
- [x] `UniformCut.NearLinearTrial` † — `near_trial`, `checked_near_trial`
- [x] `UniformCut.NearLinearWork` † — `near_bigO`, `expected_near`
- [x] `UniformCut.PaperSolve` † — `rate_trial`, `walk_trial`
- [x] `UniformCut.SampledChecks` † — `first_pivot`, `singleton`
- [x] `UniformCut.SampledSolve` † — `sampled_query`, `sampled_solve`
- [x] `UniformCut.SampledTrial` † — `trialLimit`, `sampled_trial`
- [x] `UniformCut.TrialChecks` † — `chain_cost`, `chain_trial`

### 11d

The original policy, concentration, routing, scheduling and replay arguments remain. [Game.verified](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Game/MeasuredWork.lean) and [singleton calls](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/Game/SingletonCalls.lean) link the controller to executed calls. See [the exact scope](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Uniform/README.md#execution-on-the-controllers-tapes).

- [x] `UniformCut.Adaptive` — `run`, `fixed_scale`
- [x] `UniformCut.Budget` — `probe_budget`, `tuned`
- [x] `UniformCut.Capped` † — `randomLaw`, `capped`
- [x] `UniformCut.Cauchy` — `edge_tails`, `cauchy_sketch`
- [x] `UniformCut.CauchyDensity` — `cdf`, `integral_law`
- [x] `UniformCut.CauchyFourier` — `simplify`, `transform`
- [x] `UniformCut.CauchyLaw` — `characteristic`, `standard`
- [x] `UniformCut.Clipping` — `exists_certificate`, `ratio`
- [x] `UniformCut.Complete` † — `SmallCodes`, `measured`
- [x] `UniformCut.Concentration` — `estimate_failure`, `budget`
- [x] `UniformCut.Conditioning` — `raw_rates`, `scale_interval`
- [x] `UniformCut.Core` — `alternative`, `approximation`
- [x] `UniformCut.Current` — `total_complement`, `test_bound`
- [x] `UniformCut.CutCertificate` — `ordinary_sum`, `certificate`
- [x] `UniformCut.Deterministic` — `deterministic`
- [x] `UniformCut.Draws` — `tapeLaw_probability`, `fresh_tape`
- [x] `UniformCut.Eigen` — `slow_eigenvector`, `noisy_sweep`
- [x] `UniformCut.Energy` — `entropy_cap`, `price`
- [x] `UniformCut.Entropy` — `cross_mixture`, `row`
- [x] `UniformCut.Escape` — `escape`, `fast_bound`
- [x] `UniformCut.ExactEntropy` — `rescale`, `price`
- [x] `UniformCut.Experiment` — `Replay`, `replay`
- [x] `UniformCut.Fast` — `bound`
- [x] `UniformCut.Final` — `from_routing`, `reference_game`
- [x] `UniformCut.FiniteSum` — `total_finRange`, `mag_eq_abs`
- [x] `UniformCut.Fresh` — `fresh_bound`, `union_bound`
- [x] `UniformCut.Game` — `point`, `bound`
- [x] `UniformCut.Gaussian` — `gaussian_sweep`, `gaussian_parameters`
- [x] `UniformCut.Grid` — `normal`, `probe`
- [x] `UniformCut.Ground` — `green`, `incidence_of_adj`
- [x] `UniformCut.Initial` — `reuse_current`, `test_net`
- [x] `UniformCut.InputBits` † — `approx_growth`, `power_size`
- [x] `UniformCut.InverseLaw` — `invert`, `rescale`
- [x] `UniformCut.MatchTurn` † — `horizon`, `charged`
- [x] `UniformCut.Metered` † — `bill_bound`, `near_linear`
- [x] `UniformCut.Network` — `symmetric`, `positive_definite`
- [x] `UniformCut.Observed` — `Success`, `safe_run`
- [x] `UniformCut.Oracle` — `exists_walk`, `oracle`
- [x] `UniformCut.Persistent` — `Run.stops`, `persistent`
- [x] `UniformCut.Precision` — `certify_resolvent`, `perturb`
- [x] `UniformCut.Pricing` — `average`, `half_price`
- [x] `UniformCut.Quantized` † — `roundedBatch`, `quantized`
- [x] `UniformCut.RateGlue` — `endpoint_positive`, `build`
- [x] `UniformCut.RateWalk` — `power_miss`, `sketch_batch`
- [x] `UniformCut.Rates` — `trace_exists`, `exists_rates`
- [x] `UniformCut.RealSpec` — `Run`, `uniform_sparsest_cut`
- [x] `UniformCut.Results` † — `CostBound`, `fast`
- [x] `UniformCut.Retries` — `joint`, `overhead`
- [x] `UniformCut.Risk` — `first_failure`, `returned_cut`
- [x] `UniformCut.Routing` — `integer_range`, `clipped`
- [x] `UniformCut.RunGuarantee` † — `CertifiedRun`, `run_bound`
- [x] `UniformCut.SDD` — `from_residual`, `rate_trace`
- [x] `UniformCut.Sampled` — `Program`, `sampled`
- [x] `UniformCut.Scale` — `Stops`, `search_oracle`
- [x] `UniformCut.ScheduleCost` — `risk_room`, `precision_polynomial`
- [x] `UniformCut.Score` — `value_eq`, `evaluate_work`
- [x] `UniformCut.Search` — `approximate`, `execute_correct`
- [x] `UniformCut.Sides` — `good_side`, `halves`
- [x] `UniformCut.SingleWork` † — `singleLayout`, `reference_measured`
- [x] `UniformCut.Singleton` — `singletonK_ge`, `singleton_cover`
- [x] `UniformCut.Sketch` — `samples`, `estimates`
- [x] `UniformCut.Slow` — `witness`, `dichotomy`
- [x] `UniformCut.Snapped` † — `compiled`, `snapped`
- [x] `UniformCut.Spectral` — `test`, `sweep_or_gap`
- [x] `UniformCut.Stability` — `abs_total`, `cauchy_projection`
- [x] `UniformCut.Start` — `comparison`, `initial`
- [x] `UniformCut.Sweep` — `round_down`, `finite_grid`
- [x] `UniformCut.SweepScan` — `choose`, `choose_step`
- [x] `UniformCut.TailBudget` † — `size_per_call`, `oversized_tape`
- [x] `UniformCut.Tape` † — `initial`, `program_exists`
- [x] `UniformCut.TapeRisk` † — `backward`, `sampled`
- [x] `UniformCut.UnionTests` † — `one_good`, `one_cover`
- [x] `UniformCut.VerifySolve` — `checked`, `capped_solver`
- [x] `UniformCut.Voltages` — `edge`, `final_edge`
- [x] `UniformCut.WalkChoice` — `valid`, `choice`
- [x] `UniformCut.WeightTrace` — `distribution_from`, `distribution`
- [x] `UniformCut.Weights` — `regret_from`, `regret`
- [x] `UniformCut.WorkModel` † — `budget_for`, `budget`

### 11e

The gap, finite-sign and solver-point proofs remain. [Graph evaluation](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Nonuniform/Score/Graph.lean), [component search](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Nonuniform/Components/Work.lean), [raw rounding](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Nonuniform/Batch/Work.lean) and [fair-bit reduction](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SparsestCut/Nonuniform/Supply/Reduction.lean) give the machine results.

- [x] `NonuniformCut.Algorithm` — `exact_grid`, `algorithm_success`
- [x] `NonuniformCut.Amplify` — `plan_failure`, `plan_amplified`
- [x] `NonuniformCut.Approximate` — `additive_solver`, `perturb_cost`
- [x] `NonuniformCut.Averages` — `toggle_twice`, `sum_toggle`
- [x] `NonuniformCut.Banked` † — `graph_cut_spec`
- [x] `NonuniformCut.Base` — `Valid.of_energy`, `dist_of_gram`
- [x] `NonuniformCut.Bounds` — `scale_witness`, `scale_lower`
- [x] `NonuniformCut.Clear` — `clear_entries`
- [x] `NonuniformCut.Clip` — `clip_lower_strong`, `clip_lower`
- [x] `NonuniformCut.Components` — `component_side`, `freeCut_none`
- [x] `NonuniformCut.Cube` — `cube_sharpness`, `cube_attains`
- [x] `NonuniformCut.CubeCuts` — `hamming_cuts`, `hamming_rounding`
- [x] `NonuniformCut.Density` — `rational_near_optimal`, `rational_infimum`
- [x] `NonuniformCut.DetBound` — `integer_det_size`
- [x] `NonuniformCut.Eliminate` — `rational_gram`, `rational_distances`
- [x] `NonuniformCut.Embedding` — `euclidean_embedding`
- [x] `NonuniformCut.EndToEnd` — `rounding_reduction`, `rational_guarantee`
- [x] `NonuniformCut.Entropy` — `av_div_const`, `entropy`
- [x] `NonuniformCut.Exact` — `gramDist`, `rational_rounding`
- [x] `NonuniformCut.Examples` — `signedGram`, `multi`
- [x] `NonuniformCut.Fast` — `fastScore_size`, `fastScore_cast`
- [x] `NonuniformCut.Frequencies` — `gridSet_ball`, `ball_grid_compress`
- [x] `NonuniformCut.FromGram` — `roundGram`, `gram_rounding`
- [x] `NonuniformCut.Gap` — `two_le_card_of_demand`, `integrality_gap`
- [x] `NonuniformCut.Gram` — `vectors_psd`, `real_distances_iff`
- [x] `NonuniformCut.Graph` — `graph_cut_work`, `graph_integrality_gap`
- [x] `NonuniformCut.Growth` — `pivot_growth`, `factor_polynomial`
- [x] `NonuniformCut.Height` — `small_div`, `digits_of_small`
- [x] `NonuniformCut.Local` — `growth`, `AtScale`
- [x] `NonuniformCut.Matrix` — `feasible_iff_gram`, `sdp_as_matrices`
- [x] `NonuniformCut.Mesh` — `mesh_step`, `mesh_spec`
- [x] `NonuniformCut.Minima` — `optimal_cut_of_rounding`, `transfer`
- [x] `NonuniformCut.Minor` — `det_extend`
- [x] `NonuniformCut.Moments` — `partial_exp`, `proj_exp`
- [x] `NonuniformCut.Normalize` — `normalizeGram_ready`, `Ready.feasible`
- [x] `NonuniformCut.Perturb` — `shift_psd`, `rational_perturb`
- [x] `NonuniformCut.PivotSize` — `factorList_size`, `factor_size`
- [x] `NonuniformCut.Radii` — `radii_on_grid`, `radii`
- [x] `NonuniformCut.RationalScore` — `rationalSampler_cast`, `rationalSampler_av`
- [x] `NonuniformCut.RationalSweep` — `rationalSweep_min`, `rationalSweep_wins`
- [x] `NonuniformCut.Repeat` — `seed_size`, `repeat_success`
- [x] `NonuniformCut.Rounding` — `randomized_rounding`, `nonuniform_sparsest_cut`
- [x] `NonuniformCut.Sampler` — `inc_sq`, `sample_upper`
- [x] `NonuniformCut.Scales` — `rationalScales_card`, `rationalScales_spec`
- [x] `NonuniformCut.Separation` — `retention_pos`, `sample_lower`
- [x] `NonuniformCut.Smoother` — `smooth_scale_on_grid`, `smooth_scale`
- [x] `NonuniformCut.Success` — `capped_le`, `truncated_success`
- [x] `NonuniformCut.Sweep` — `threshold`, `sweep`
- [x] `NonuniformCut.Tape` — `error_bound`, `high_probability`
- [x] `NonuniformCut.Tolerance` — `SolverPoint`, `solver_point_exists`
- [x] `NonuniformCut.Transport` — `labelEquiv`, `transport`
- [x] `NonuniformCut.Weight` — `scaleWeight`, `scaleWeight_spec`
- [x] `NonuniformCut.Zero` — `endpoint_lower`, `zero_or_lower`

### 11f

[Trajectory rationality](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmMath/Discrepancy/Algorithm/Trajectory.lean) supplies both operands to [the comparison](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/Discrepancy/Algorithm/TrialTest.lean).

- [x] `Discrepancy.Trajectory` † — `visited_rational`, `trial_test`

### 11g

The exact algorithms retain their pure definitions. [Packed tests](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/Discrepancy/Gaussian/DenseRAM.lean), [column selection](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/Discrepancy/Projector/Columns/Work.lean), [interpolation](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/Discrepancy/Gaussian/Interpolation/Work.lean), [scale search](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/Discrepancy/Gaussian/Dyadic/Work.lean) and [inversion](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/Discrepancy/Gaussian/Inverse/Work.lean) use the rational RAM.

- [x] `Discrepancy.Charpoly` † — `scaleFor_spec`, `rational_grid_signing`
- [x] `Discrepancy.ColumnScan` † — `fin_prefix`, `scanColumns_spec`
- [x] `Discrepancy.Exact` † — `inverse`, `inverse_correct`
- [x] `Discrepancy.ProjectorRun` † — `projection`, `projection_eq`
- [x] `Discrepancy.RowSelect` † — `cost_bound`, `rational_column`

### 11h

The existence, potential, trajectory and signing proofs remain. [Round calls](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/Discrepancy/Algorithm/RoundWork.lean) charge the actual selection and update schedule on the [specified operands](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/Discrepancy/README.md#what-is-timed).

- [x] `Discrepancy.Base` — `projected_column`, `projected_descent`
- [x] `Discrepancy.Binomial` — `second_index`, `moments`
- [x] `Discrepancy.Branch` — `branch_exists`, `reverse_path`
- [x] `Discrepancy.Bridge` — `real_slack_of_bound`, `controlled_of_small`
- [x] `Discrepancy.Cauchy` — `freeze_estimate`, `paired_estimate`
- [x] `Discrepancy.Clip` — `spectralCap`, `spectralCap_reserve`
- [x] `Discrepancy.Column` † — `directions`, `round_correct`
- [x] `Discrepancy.Combine` — `combined_curvature_bound`, `combined_curvature`
- [x] `Discrepancy.Compact` — `level_compact`, `exists_best`
- [x] `Discrepancy.Compression` — `sq_le_scalar`, `axis_bounds`
- [x] `Discrepancy.Costs` — `counts`, `counts_bound`
- [x] `Discrepancy.Cubic` — `value_smooth`, `cubic_derivatives`
- [x] `Discrepancy.Curves` — `Small`, `Controlled`
- [x] `Discrepancy.Determinant` — `detRun`, `detRun_correct`
- [x] `Discrepancy.Direction` — `weighted_direction`, `good_direction`
- [x] `Discrepancy.Disk` — `disk_holomorphic_inverse`, `disk_model_of_perturbations`
- [x] `Discrepancy.Examples` † — `edgeExample`, `rowsExample`
- [x] `Discrepancy.Existence` — `endpoint`, `signing`
- [x] `Discrepancy.Faces` — `round_le`, `rounding`
- [x] `Discrepancy.Freeze` — `freeze_sum`, `freeze_trial`
- [x] `Discrepancy.Grid` — `bcap`, `bcap_reserve`
- [x] `Discrepancy.GridSlopes` — `bcap_Q_rational`, `bcap_slopes`
- [x] `Discrepancy.Init` — `initial_feasible`, `normalized_of_endpoint`
- [x] `Discrepancy.Local` — `gap_continuousAt`, `local_min_of_best`
- [x] `Discrepancy.Moment` — `moment_deriv_eventually`, `moment_continuousAt`
- [x] `Discrepancy.Normalization` — `normalized_variance`, `signing_of_normalized`
- [x] `Discrepancy.OrderedScan` † — `Scanned`, `real_scan`
- [x] `Discrepancy.Perturb` — `cubic_small`, `freeze_small`
- [x] `Discrepancy.Pieces` — `cap_and_slopes_rational`, `piece_moments`
- [x] `Discrepancy.Positive` — `margin_bound`, `pd_eventually`
- [x] `Discrepancy.Power` — `reserve_change`, `reciprocal_slack_bound`
- [x] `Discrepancy.Program` — `snap`, `freeze`
- [x] `Discrepancy.Quantitative` — `flip_curvature`, `normalized_trial`
- [x] `Discrepancy.RationalData` — `trialJac_rational`, `rational_data`
- [x] `Discrepancy.RationalDirection` † — `FromColumn`, `rational_good_direction`
- [x] `Discrepancy.RationalProjector` — `rational_column`, `rational_cost_column`
- [x] `Discrepancy.RealRows` — `ProjectedDirection`, `real_direction`
- [x] `Discrepancy.Reset` — `Feas.enlarge`, `Feas.reset`
- [x] `Discrepancy.Rounded` — `controlled_center`, `rounded_trial`
- [x] `Discrepancy.Rows` — `rational_cost_column_of_basis`, `rational_direction`
- [x] `Discrepancy.Run` — `Visited`, `visited_output`
- [x] `Discrepancy.Scalar` — `barrier_second_le`, `barrier_descent`
- [x] `Discrepancy.Scale` — `positive_eval`, `charpoly_test`
- [x] `Discrepancy.Search` — `machine`, `certified`
- [x] `Discrepancy.Select` — `linear_smul_ineq`, `select_direction`
- [x] `Discrepancy.Snap` — `rationalIndex_eq`, `rndRat_cast`
- [x] `Discrepancy.Solve` † — `trajectory`, `solve_correct`
- [x] `Discrepancy.Start` † — `initial`, `start_le`
- [x] `Discrepancy.State` — `IsBest`, `Endpoint`
- [x] `Discrepancy.StepCount` — `estimates_of_freeze`, `estimates_of_pair`
- [x] `Discrepancy.Support` — `projector_rational`, `support_rational`
- [x] `Discrepancy.Surrogate` — `budget`, `grid_signing`
- [x] `Discrepancy.Tangent` — `curvature_of_unit`
- [x] `Discrepancy.Trial` — `trialM_pd`, `trialM_margin`
- [x] `Discrepancy.Unique` † — `projected_unique`, `Input.directions_unique`
- [x] `Discrepancy.Unit` — `unit_factor`, `select_unit_direction`
- [x] `Discrepancy.WeightedCap` — `slopes_with_support`, `slopes`

### 12a

[Rational specialization](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/Rational/Transfer.lean) and [block reflection](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/Rational/Block.lean) use the ordered field instance.

- [x] `RealRAM.RationalRAM` † — `execute`, `agreement`

### 12b

[BitComplexity](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/BitComplexity/README.md) retains the fraction, signed arithmetic and wire accounting specific to the original encodings. [Tape execution](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/BitComplexity/Streaming/TapeDot.lean) and [simulation](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/BitComplexity/Wire/RAM/Transfer.lean) use CSLib machines.

- [x] `MatrixAlgorithms.Banked.BitDot` † — `paired`, `mixed`
- [x] `MatrixAlgorithms.Banked.DotAgreement` † — `rational_dot`, `sameDot`
- [x] `MatrixAlgorithms.Banked.IntegerDot` † — `encode`, `injective`
- [x] `MatrixAlgorithms.Banked.StreamingDot` † — `scale`, `streaming`
- [x] `MatrixAlgorithms.Banked.WireDot` † — `compiledDot`, `twoMachines`
- [x] `RealRAM.BitArithmetic` † — `mac_value`, `mac_width`
- [x] `RealRAM.BitMachine` † — `addShift`, `multiply`
- [x] `RealRAM.BitTape` † — `simulate`, `tapeDot`
- [x] `RealRAM.Fraction` † — `growth`, `growth_bits`
- [x] `RealRAM.Wire` † — `simulate`, `bound`
- [x] `RealRAM.WireArithmetic` † — `below`, `equal`
- [x] `RealRAM.WireBound` † — `size`, `priced`
- [x] `RealRAM.WireChecks` † — `empty`, `cancel`
- [x] `RealRAM.WireCompiler` † — `env_bind`, `correct`
- [x] `RealRAM.WireExpr` † — `real_eq`, `guard_eq`
- [x] `RealRAM.WirePrice` † — `unary_size`, `series_size`
- [x] `RealRAM.WireRules` † — `right`, `change`
- [x] `RealRAM.WireStore` † — `writeNat`, `writeQ`
- [x] `RealRAM.WireTape` † — `rewind_steps`, `execute_steps`

### 12c

Removed the obsolete roots, interpreter, stack compiler, balance proofs and runner. The [replacement rationale](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/COMPARISON.md#verification-framework) covers assembly and [the wire checks](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/AlgorithmTests/Bits/Wire.lean) exercise the original smoke cases.

- [x] `GraphAlgorithms.Banked` †
- [x] `MatrixAlgorithms.Banked` †
- [x] `PhaseTwoSmoke` † — `check`, `main`
- [x] `RealRAM` †
- [x] `RealRAM.Flat` † — `Steps`, `assembled`
- [x] `RealRAM.FlatBalance` † — `net_le`, `registerBound`
- [x] `RealRAM.FlatCompiler` † — `guardedSim`, `simulation`
- [x] `RealRAM.FlatControl` † — `earlyExit`, `continueBody`
- [x] `RealRAM.FlatExpr` † — `real_spec`, `test_spec`
- [x] `RealRAM.FlatRandom` † — `randomLoop`, `random_simulation`
- [x] `RealRAM.FlatSampler` † — `fails`, `sampler_failure`
- [x] `RealRAM.FlatTransfer` † — `wordWidth`, `vector`
- [x] `RealRAM.Machine` † — `Code.times`, `zeroSteps`
- [x] `RealRAM.PhaseTwo` † — `solverAnswer`, `three`

### 12d

[Lake targets](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/lakefile.toml), [audit](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/Audit.lean), [replay](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/Replay.lean) and all library roots reflect the final dependency graph.

- [x] `Audit` †
- [x] `Discrepancy` † — `signing_operatorNorm`
- [x] `GraphAlgorithms`
- [x] `MatrixAlgorithms`
- [x] `NonuniformCut` †
- [x] `RAMLib`
- [x] `Replay` — `main`
- [x] `UniformCut` †

## Documentation and project files

Kept the toolchain, manifest, Nix shell and ignore rules. Replaced the RealRAM target with BitComplexity. Consolidated DESIGN, MODEL, ROADMAP, PHASE_TWO and RealRAM-Phase-3 into the [project guide](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/README.md), [solver analysis](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/SPARSE_SOLVER.md), [comparison](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/COMPARISON.md) and seven library guides.

## Evidence and differences from the baseline

This chronological log records the state at each subphase. Later entries supersede interim dependencies, counts and open items.

- Initial inventory and baseline build complete. No migration credit for the baseline Frontier modules.
- 7a implemented in `RAMLib.GenericRAM.Composition` and `RAMLib.Algebraic.Function`. A single answer must work at every admitted width. The existing vector, energy and score theorems now use the common export rule without changes to their constants. `lake build MatrixKernels GraphAlgorithms` passed. The banked ledger entries remain open until the clients have migrated.
- 7b added `Realizes.foldRange` and `Realizes.loop` on Frontier's `loop_potential_state`. Fixed-cost iteration now specializes the fold using Mathlib's `List.foldl_const`. The countdown regression and `MatrixAlgorithms.RichardsonWork` build, retaining the full iteration bound.
- 7c added memory replay, a bound on combined footprint size, and scratch allocation at 4n + 3 for an already supplied fill value, word one and cursor. The one-past pointer must fit. `lake build RAMLib` and kernel replay passed for all 12 modules.
- 11e, graph subphase. Removed `NonuniformCut.Banked`. The graph cost theorem now calls `GraphAlgorithms.energyAt` on a stored input with arbitrary trailing memory and arbitrary registers except for the caller's output pointer. Only the destination changes. The block costs at most 17m + 13, replacing the banked 25m + 6. The fresh-input asymptotic theorem is unchanged. The audit rejects even indirect legacy imports from NonuniformCut. Rational rounding and finite-bit implementation obligations remain open.
- Graph subphase verification passed the full build, the axiom audit (15,282 declarations), and kernel replay for GraphAlgorithms and NonuniformCut.
- 11f replaced the trajectory's banked comparison with `Discrepancy.TrialTest`. `Input.trial_test` now gives assembled executions on both the rational and real algebraic RAM for every visited trial. The original 12-step upper bound covers input reads, the decision, the store and halt at widths ≥ 4. Inputs remain in place. Equality and strict rejection have regression proofs. Discrepancy built and kernel replay passed for 89 modules. The trajectory still imports banked elimination transitively via row selection and interpolation.
- 8a, indexed operations. Deleted `MatrixAlgorithms.Banked.Movement` and `Agreement`. Gather and scatter now have framed kernels and uniform function theorems at 9m + 10 and 11m + 12 including halt (previous block budgets 7m + 3 and 11m + 3). Gather can target disjoint storage or reuse its index list. A preceding contribution list avoids one-past overflow for zero updates. List sum uses the shared reduction behind dot, at 6n + 9 including halt. `Realizes.pair` preserves both results, and `Realizes.skip.view` handles projections. The original sum and dot aliases duplicated `Vector.add_work` and `Vector.dot_work`.
- 8b, sparse product and view. `COO.product_spec` zeros the output and scatters all entries at 4m + 16z + 7 (previous banked block 5m + 15z + 6). `COO.mv_sparse` includes input access, output header and halt at 4m + 16z + 25. The logarithmic width accounts for all three lists, the vector and the output. `Arrays.swap` exchanges the index roles without a memory operation. The banked kernel still has operator and bilinear clients. MatrixAlgorithms and GraphAlgorithms built, including duplicate and empty tests. Kernel replay passed for the 40 modules imported by MatrixAlgorithms.
- 8b, physical transpose. Removed the banked transpose module and unused banked view. `Kernel.copy_spec` handles both tagged cell types and forward-safe overlap. `COO.transpose_time` copies headers and values to fresh storage and exchanges dimensions at 21z + 49 including halt (formerly 18z + 21 with separate banks and destructive header swap). `transpose_work` counts z, including z = 0 with the largest fitting dimension. All cells outside the new table are preserved.
- 8b, diagonal multiplication. Deleted the unused banked diagonal proof. `Kernel.diagonal_spec` proves Mathlib diagonal multiplication for independent source and output pointers, including either alias. `Vector.diagonal_work` overwrites the first operand at 10n + 9 including halt, with the previous block budget 10n + 3. This completes the native operations in 8b. Deleting the remaining banked sparse module depends on the clients in 8c–d.
- 8a, extrema. Recovered the range and order guarantees for both extrema. The assembled programs use 7N + 2 including halt for N ≥ 1 (previous block budget 10N + 7). Reused the reduction setup for list sum, the ordered RAM for discrepancy, and the comparison rule for cut score. Deleted the banked minimum proof. The banked maximum proof still has a smoothing client in 9b. The matrix, graph, smoothing and discrepancy builds passed.
- 8c, bilinear forms. `Bilinear.compute` works with arbitrary scratch and an input slice. For a product including pointer setup costing M, the assembled program takes ≤ M + 9m + 6 including halt (formerly M + 12m + 6 before flat compilation). The dense bound is 9mn + 20m + 24 and the sparse bound 13m + 16z + 33. `Realizes.workAt` separates the size used to count work from the extent used for word width. The input and a max(m, 1)-cell buffer must fit, with one-past arithmetic for the product. Replaced the two flat transfers and the banked regression proofs for zero rows, zero columns and repeated entries. The remaining flat peak proofs still support Richardson, and the banked bilinear storage and programs still support operators. Full build, audit of 15,821 declarations and MatrixAlgorithms kernel replay of 48 modules passed.
- 8c, contiguous arithmetic. Shared the banked and native enumeration in the independent `MatrixAlgorithms.Flat` module. The encoding specifies both dimensions and a length-prefixed vector. Deleted banked addition, scaling and trace. Native instruction bounds including halt are 10mn + 10, 8mn + 10 and 8n + 9, respectively, replacing 9mn + 6 for the first two and 14n + 6 for trace. `Kernel.zip_spec` supports independent destinations and safe aliases. Shape words must fit even when the entry count is zero.
- 8c, row-major transpose. The program writes a fresh contiguous table at 11mn + 20 instructions including its three header words and halt (formerly 17mn + 6 for the data). Division and remainder each require a positive divisor. A `Fin (n*m)` index implies positivity, so an empty output executes neither operation. The 2 by 0 regression returns the 0 by 2 shape. MatrixAlgorithms built. Banked transpose is still needed by elimination and rank testing.
- 8c, matrix multiplication. `Dense.Product.compute` writes a full table to arbitrary scratch after the two inputs. `mul_work` charges 20mkn + 4mk + 33 including halt, for m by n times n by k. The width bound includes the mkn loop counter, which must fit as well as the input and output. `Kernel.zeroScatter_spec` now serves dense and COO multiplication. Assembled checks verify the nonempty rectangular example and four zeros for the empty contraction. This completes the native dense operations. Legacy consumers of `mmTerm` and `trans` include Gram tests and inversion in 9d.
- 8a, exact time and composition. `RAMLib.Algebraic.scanExact` strengthens counted tabulation for fixed-cost elements. `Vector.add_exact` proves exactly 10n + 9 assembled instructions on arbitrary trailing memory. Instead of an unbounded natural bank peak max(n,3), all accesses and computations succeed at every width ≥ 8 fitting 2n + 2 cells. `undercharge` uses Frontier determinism, and `add_not_free` and `dot_not_free` exclude every zero-cost block even before halt. `twice_work`, `square_work`, and `squared_work` recover x + 2y, ‖x‖² and ‖x + y‖² at 20n + 12, 7n + 9 and 17n + 14 including halt. Deleted the banked examples, addition and composition clients and flat addition transfer. The remaining placement lemma supports Shared and the input layout supports WireDot. Full build, 16,166-declaration audit, 58-module matrix replay and the example in MODEL.md passed.
- 8a, coordinatewise operations. `Kernel.Binary` prices a supplied field operation separately from loop overhead. Subtraction costs 10n + 9, min and max 11n + 9, division 13n + 9 and reciprocals 12n + 7 including halt. Each reciprocal previously had a banked budget of 8 per element plus 3 setup. `checkedDiv` guards the partial machine instruction to preserve the old total quotient and reports zero divisors. Removed the old reciprocal, scale and sum-of-squares blocks or proofs. All native primitives in 8a are available. Legacy vector clients still use the banked dot, copy, zip and maximum routines. Full build, axiom audit of 16,237 declarations and 60-module matrix replay passed.
- 8d, direct and repeated applications. `Operator.Implements` accepts an ordinary rectangular linear map and query-dependent cost. `dense_spec`, `sparse_spec`, `diagonal_map` and `identity` use m(9n+11)+7, 4m+16z+15, 10n+4 and 7n+3 instructions. The four register moves in `invoke` are additional. Removed banked composition and two-query proofs. `compose` uses separate slices even for two sparse matrices. `twoQueries` charges 7n+14 beyond the two calls, formerly 6n+3. `Ready.put` checks consistency of replacement requests, and `Implements.query` preserves all other memory at return. Stronger confinement of every intermediate write in the original service remains to be recovered. The matrix root and PhaseTwo built, including a live-neighbour regression, and kernel replay passed for 64 modules.
- 7c and 8d, intermediate stores. `AtOps` checks instructions at reachable states using Frontier's successful execution relation. `WritesIn` restricts even a store of the value already present. The allocator, counted updates, scatter and direct operators prove this property. Tabulation and scatter require store-free element blocks, which all current instances satisfy. `Implements.query_writes` recovers the temporary-write guarantee. Retired `MatrixAlgorithms.Banked.OperatorService` and its setup and write checks. Full build, audit of 16,395 declarations, RAMLib replay (14 modules) and MatrixAlgorithms replay (65 modules) passed.
- 8d, shared product. Removed banked Shared, its schedule and the last VectorAdd placement code. Wire proofs now name their input layout directly. Replaced the generic operator bilinear and squared-product clients. `Shared.once` exposes the one call between setup and finish. The output (‖Ax‖², Ax+y) costs M+17m+31 including halt for either placement, previously M+21m+9 before flat compilation. Scalar results alone cost M+9m+25. The matrix block length is explicit in the input and setup reads it. MatrixAlgorithms and PhaseTwo built. Matrix replay passed for 69 modules, including duplicate-coordinate and zero-row executions with both placements.
- 8d, preconditioned loop. `Preconditioned.program_spec` allows arbitrary trailing cells and records the execution boundaries of both linked calls at every index below k. It uses 20 setup instructions, two to exit and one halt. Per step it charges both query prices plus 21n+23 (previously 21n+8 with 3 initial steps and no halt). `solve_uniform`, `solve_work` and `solve_approx` export the trajectory price and the conditional Euclidean guarantee. Disjoint matrix slices allow unrelated sparse lists. Register 15 holds the rate because scatter reuses 11 for its allocation limit. The alternate placement needs a third temporary vector. MatrixAlgorithms built and 74 modules replayed. Concrete costs and retirement of the previous solver remain.
- 8d, diagonal preconditioning. Dense and COO programs cost 23+k(9n²+42n+34) and 23+k(35n+16z+42) including halt. Uniform constant 42 replaces 40 and includes explicit pointer setup and loop charges. The maximum one-past scratch addresses are n²+7n+9 and 6n+3z+11. Both require the encoded count to fit. The two-step duplicate example returns [3] within 241 instructions with either placement. Deleted ten superseded modules including both solver transfers and the old operator wrappers. Freivalds still calls the banked dense kernel and the bit proof still uses inner. Full build, audit of 16,222 declarations, MatrixAlgorithms and RealRAM replays (76 and 193 modules) and the solver tutorial passed.
- 8d, left folds. Deleted the Body expression language and its interpreter and compiler. Kernel.Binary is shared with pointwise arithmetic. A scalar block of cost b gives a List.foldl from zero costing (b+5)n+9 including halt. The order regression returns −5 from [7,2] with reversed subtraction. Existing zipWith_spec supports live parameters and aliasing, including maps with the two sources equal. copy_spec covers self-copy and separate output. Full build, audit of 16,072 declarations and replay of 77 matrix modules passed.
- 8e, ordered edits. Factor, adjoint, quality, contraction and accuracy proofs now depend only on mathematics. Shifted Laplacian and local degree results use the same factor. All Schur and UniformCut clients use these definitions. Generalized scatter to read its evolving destination and shared its indexed multiplication with the COO product. A forward pass costs 16q+3 and a backward pass 18q+3 for q edits, previously 15q+3 and 35q+3. Only the vector can be written. Two checked subtractions form the reverse index inside the loop. The remaining banked FactorPass supplies the solver pending replacement of its correction and graph interfaces. Full build, audit of 16,110 declarations, and RAMLib, matrix and graph replays (14, 79 and 26 modules) passed.
- 8e, factored corrections. Stored in-place correction costs 34q+13n+26 including pointer setup and guarded division, replacing 50q+10n+9. The reusable operator costs 34q+20n+30 with a paid input copy. Raw pivot values, including zeros, retain the execution bound. A COO system and supplied factor cost 23+k(45n+16z+34q+68) through halt. The energy theorem requires the original positive factor and quality certificate, a symmetric operator, zero start, unit rate and k=4p in the input. Graph setup and factor construction remain under 9f and 10d. FactorPass remains for the old graph solver until those clients switch. Full build and audit of 16,219 declarations passed. All 83 matrix modules replayed, including dependent edits and zero pivots with both scratch placements.
- 9a, flow energy. Removed the banked program and reused the dot-product traversal for arbitrary binary reductions. The independent resistance and signed flow vectors cost at most 10m+11 instructions through halt, previously 15m+6 before compilation. Zero resistance and negative flow give the expected exact result. Full build, audit of 16,232 declarations and replay of 33 graph and 83 matrix modules passed.
- 9a, endpoint operators. Application.run reads the row count, vector and length-prefixed matrix, writes the output outside the input and charges 11 steps including halt beyond the verified operator. On three separate edge arrays, Bx costs 14m+22, Bᵀy costs 4n+23m+29, Lx costs 4n+38m+29 and degree costs 4n+22m+26. Previous banked prices were 11m+3, 5n+24m+9, 5n+40m+9 and 5n+22m+9 before compilation. Width includes all cells. Removed the banked incidence and transpose programs and simple graph wrapper. Edges.simple_spec and Graph.cells_inj use the same graph. The full build, audit of 16,452 declarations and graph, matrix and UniformCut replay (55, 84, 236 modules) passed. Graph checks exercise loops, parallel edges, isolates, zero edges and signed flows.
- 9b, 9e and 11b, mathematical dependencies. The resolvent, stopped walk, outflow, edge loads, path examples and all smoothing analysis now import only mathematical results. UniformCut.Electrical uses the graph theorems and the independent score bridge. Audit rejects transitive banked imports there. No cost or setup claim is discharged by these changes. ElectricalPath and Smoothing still have separate banked program proofs to replace. Full build, audit of 16,452 declarations and replay of 62 graph modules passed.
- 9b, smoothing. Removed the two banked smoothing modules and banked extrema. The machine computes degrees, B, the guarded reciprocal and the zero start. It reuses one scratch vector and preserves everything outside scratch and result, including the input. The assembled program costs 15n+22m+49+k(19n+38m+30) through halt, replacing 38+20n+22m+k(14+23n+40m). The same geometric bound holds for every minimizer. Checked the one-step optimum in 207 instructions and the empty case with arbitrary scratch. Full build, audit of 16,594 declarations and replay of 70 graph and 84 matrix modules passed. Refinement is still open.
- 9a, cut evaluation. The energy and count loops now share the matrix register file. The standalone proper-side function still costs 17m+6n+25 through halt. For arbitrary sides, Cut.evaluate_keep writes at a supplied destination and guards division by zero. It leaves all other cells intact for 17m+6n+30 instructions, previously 25m+9n+31. The four-vertex path and empty-side calls cost at most 105. Removed the old layout, complexity transfers and duplicate Laplacian example. The old evaluator is still called by sweep and list marking. Full build, audit of 16,614 declarations and replay of 72 graph and 77 NonuniformCut modules passed.
- 11a, scoring lists. The input is an edge list, n, and an unordered length-prefixed list of k vertex indices. The machine copies the indices, clears the n output entries, scatters one per index, and scores the live indicator. The proof uses distinctness and positive balance. Total time through halt is 54+10n+17k+17m, previously 37+24n+25m. The reverse-order path returns (1,2,1/2) in at most 179 instructions. The reference and measured controller proofs are independent of RAM. Audit now checks this transitively, along with the list checks. The old SparseTests accumulation program remains in SparseScatter pending recovery of its exact timing. Full build, audit of 16,717 declarations and replay of UniformCut (242 modules), graph (72) and matrix (84) passed.
- 7b, 8a and 11a, exact sparse accumulation. scanFromExact supports arbitrary starting offsets. alloc_spec and the straight-line scatter folds now give exact executions, retaining intermediate write confinement. Indexed.weighted_work uses supplied amounts, keys and a destination count. UniformCut.SparseTests.scatterRAM_time proves exactly 4n+11u+18 instructions through halt, replacing 5n+11u+6. A reusable call initializes its own zero register for the same cost. accumulation_time links the capacity, price and score passes to writes. Generation of their streams remains separate. Repeated indices, zero increments and empty input are checked. Removed the banked scatter and time proof. The full build, audit of 16,751 declarations and replays of RAMLib (14), matrix (85), graph (72) and UniformCut (243) passed.
- 9a, composed energy. EnergySum.energy_of_sum adds two independent inputs, invokes the stored Laplacian and applies the shared dot-product return block. All input cells survive. The bound is 23n+38m+49 through halt, previously 27n+40m+18 before compilation. The parallel-edge regression computes 45 in at most 232 steps. Removed the old composition. Full build, audit of 16,806 declarations and graph replay (76 modules) passed.
- 9b, conditional refinement. Reused smoothing's iteration layout. The contract allows a nonlinear correction and mutable persistent scratch. Only range residuals require a query guarantee. The error theorem applies to every solution on every supported consistent input. The assembled time P+4n+31+k(Q+24n+38m+37) replaces P+5n+6+k(Q+25n+40m+17). Width accounts for solver scratch independently of time. Removed the old solver and examples. The projection example runs two steps on a singular graph in at most 325 instructions. Full build, audit of 16,897 declarations and kernel replay of GraphAlgorithms (81 modules) and RealRAM (195) passed.
- 7a–b and 9c, width and descent. Added checked index stores, comparison rules and a descending loop rule derived from Frontier’s loop_invariant_state. Proved successful algebraic runs persist at larger widths with the same data and exact price, including partially defined tests. Frontier's Exec.map requires equivalence of positive tests on all states, which can fail when widening removes a fault. Solves.of_runs uses the least admitted width to extract one answer for all widths. RAMLib builds and kernel replay passed for 15 modules.
- 9c, tournament sort. MatrixAlgorithms.Tournament proves order and inverse ranks independently of storage. Replaced the pure banked dependency and removed duplicated depth and repair lemmas. The full assembled program takes at most 24+59n+19n⌊log₂ n⌋ steps including both length headers and halt. The old block bound was 11+218n+93n⌊log₂ n⌋. The search theorem accepts ties, returns the same permutation at all supported widths and covers n=0. Verified scratch framing on arbitrary initial memory. The banked code still serves the pending sweep. Full build, audit of 17,181 declarations and replay of 92 MatrixAlgorithms modules passed.
- 9c and 11a, threshold sweeps. Removed the banked sort, countdown, sweep, score evaluator and phase checks. The scan with supplied ranks costs 48n+41m+52 before halt. With sorting the assembled bound is 107n+41m+19n⌊log₂ n⌋+61, replacing the block budget 305n+60m+93n⌊log₂ n⌋+46. Copy and evaluation add 13n+17m+37. Both search theorems preserve strict thresholds on both sides of a median, the smaller-side convention, and O(m+n log n) for nonconstant scores. Verified path bounds of 764 and 904 through halt. UniformCut.SweepRAM retains the hypothesis on the iterate and walk and is now checked for transitive banked dependencies. Generation of the controller's own event stream remains in 11d. Full build, audit of 17,228 declarations and kernel replay of GraphAlgorithms (102), UniformCut (249) and RealRAM (173) passed.
- 9d and 11g, executable and mathematical dependencies. Moved the ordered-field reduction invariant, pivot proof, executable inverse, singularity test and embedding theorem into MatrixAlgorithms with no machine imports. The new solve_map separates field transport from the solver implementation. Discrepancy.Exact now has an audit check against transitive banked imports. The machine bridge for interpolation and the Gram test still use the old solver. No machine cost is discharged in this step. Full build, audit of 17,229 declarations, executable examples and kernel replay of 93 Discrepancy modules passed.
- 9d, total inversion. PivotColumn and PivotUpdate compute every reduction stage using guarded division. The product of the pivots yields a success bit even at dimension zero. CheckedInverse returns the inverse or the zero matrix on singular input, with the source preserved. Elimination.inverse_cubic charges 48n³+23n²+23n+36 through halt including the output header, replacing the nonsingular block bound 75n³+22n²+23n+9. The empty matrix, singular scalar and exchange matrix execute in exactly 36, 130 and 558 instructions. The old inversion code still supplies solves, Gram tests and electrical setup. Full build, audit of 17,401 declarations and replay of 101 matrix modules passed.
- 9d and 11g, systems and interpolation. RowMatVec applies contiguous rectangular data. The standalone total solve costs 48n³+37n²+27n+41 through halt (formerly 75n³+43n²+28n+18 for the nonsingular block). The residual equation still requires invertibility. Two solves sharing the inverse cost 48n³+51n²+31n+60. Elimination.solve_cast and Discrepancy.Charpoly prove exact execution for either component and for the pair returned by coeffRun. Both assume a supplied grid and sample data. Grid generation and determinant sampling are separate obligations. Removed Banked.Cubic. Transitive audit includes Charpoly. Full build, audit of 17,516 declarations and replay of MatrixAlgorithms (105) and Discrepancy (114) passed.
- 9d and 11g, row independence. The shared row_gram_iff uses Mathlib's rank_self_mul_transpose over ordered fields. Dense.gramCheck forms the transpose and Gram product, runs checked elimination and stores a scalar flag. The execution costs 51+11dm+23m+27m²+20m²d+48m³ through halt, previously 48+17dm+30m+27m²+46m²d+75m³. Tests cover zero rows, zero columns and the identity. Removed Banked.Regularity. Discrepancy.DenseRAM hosts all three packed-input bridges and sums the exact test prices. RowSelect and Charpoly now import only the mathematics. All Discrepancy modules are free of banked dependencies, enforced transitively. The full selector, projector, sample generation and downstream counts remain open. Full build, audit of 17,587 declarations and replay of Discrepancy (108), MatrixAlgorithms (108) and RealRAM (171) passed.
- 9e and 11b, dense shifted systems. LapMatrix builds a row-major diagonal plus Laplacian using a cleared buffer, a diagonal scatter and four edge passes. The unit variant takes 4n²+10n+62m+25 instructions from live pointers and the supplied-diagonal version takes n more. LapSolve solves from three edge arrays and two length-prefixed vectors. UniformCut.DenseSolve now gives actual Frontier execution and a uniform search theorem with the existing SDD assumptions and all residual and energy tolerances. Time from graph through halt is 48n³+41n²+38n+62m+74, replacing 75n³+69n²+49n+96m+43. The banked diagonal adjustment and memory predicate still needed by ExactElimination are local to that client. Audit protects DenseSolve transitively. Full build, audit of 17,752 declarations and replay of graph (121) and UniformCut (278) passed.
- 9e, electrical responses. ShiftedSolver keeps arbitrary prepared data in a persistent memory range and handles every RHS. The dense version computes P once with no connectivity or degree assumption. Each readout adds 17m+10n+28 to the solver query. The program returns two length-prefixed vectors and the limiting escape mass. The assembled dense bound is 48n³+41n²+47n+79m+116 including halt, replacing 75n³+69n²+43n+110m+57. Verified 4,269 instructions on the unit path, previously 6,463. Removed the banked solver, readout, cut aliases, path test, complexity and inverse. Banked.ElectricalMatrix is still required only by UniformCut.ExactElimination. Full build, audit of 17,779 declarations and replay of graph (127), RealRAM (156) and UniformCut (276) passed.
- 9f, Schur mathematics and prepared solves. Moved the network, pivot, exact factorization, grounding, clique law and error arguments to the mathematical library. Schur.packed_query solves every consistent system, including singular ones, directly on a packed factor, preserving its memory. The in-place query costs 34q+13n+26 instructions for q stored edits. Graph assembly and factor construction are separate obligations. The old builder and randomized clients still use the shared mathematics. Full build, audit of 17,804 declarations and replay of graph (141) and RealRAM (156) passed.
- 9f, Schur matrix pass. RankOne shares the nine-instruction row addition between Gauss–Jordan and the Schur update. Machine.replace_spec proves the exact separated matrix including the stored pivot and the memory frame in 24n²+10 instructions given the multipliers. It works at zero pivots. The column, edit table and outer scan are tracked separately. Full build, audit of 17,853 declarations and kernel replay of matrix (109) and graph (143) passed.
- 9f, all pivot stages. SchurEdits filters each column to strictly negative off-diagonal entries and appends the three edit components in order. SchurWrite computes guarded multipliers and establishes the list and column invariants together. SchurStage.stages_spec (namespace Schur.Machine) proves the complete raw factor in 24n³+23n²+20n+2 instructions from a live matrix and empty table. Setup and compaction remain separate, as does retirement of the old ExactElimination client. Full build, audit of 17,985 declarations and replay of graph (146) passed.
- 9f, packed builder. COO.compact_spec packs three variable-length arrays in place in 14q+15 instructions. Schur.Machine.setup_spec constructs the exact packed factor from graph cells and a shift vector, preserving the entire input including the RHS. Setup costs 24n³+27n²+43n+14q+62m+79. Zero pivots are checked before division and represented by one in the final vector. Full build, audit of 18,095 declarations and replay of matrix (109) and graph (149, including Compact) passed.
- 9f and 11b, complete exact elimination. SchurCall restores the factor pointers, retains every input and returns a length-prefixed answer in 34q+20n+37 instructions. SchurWork and UniformCut.ExactElimination prove full Frontier search from edge arrays, diagonal and RHS through halt in 24n³+75n²+63n+62m+117, formerly 84n³+122n²+95n+96m+48. Logarithmic width uses constant 9 to fit the assembled code. The strict case meets every SDD tolerance and the nonnegative case solves any consistent singular system. The chain, four-vertex path, disconnected and empty cases take at most 1,753, 3,291, 1,691 and 117 steps. Removed banked Schur construction and ElectricalMatrix. IncidenceEmit still has its own banked edit table for sampled elimination. Audit protects ExactElimination, ExactChecks and Chain transitively. Full build, audit of 18,033 declarations and replay of graph (151), matrix (110), RealRAM (152) and UniformCut (288) passed.
- 8d and 9f, prepared Richardson queries. Generalized the existing loop proof to separated input, output and scratch buffers. Its original layout, rates, costs and per-iteration call history are unchanged. Prepared.fromZero_spec (namespace Preconditioned) allocates the iterate and returns a header pointer for a unit-rate solve after persistent data. It adds 4n+15 instructions to the sum of iteration charges, including zero iterations. Full build, audit of 18,112 declarations and replay of matrix (111) passed.
- 9f, shifted graph operator. Edges.setup shares the unpacking proof between all sparse graph operators. Edges.shiftedLap accepts the original edge and shift arrays, costs 17n+38m+24 per invocation and has a standalone Frontier theorem including initialization and halt. No degree condition or spectral assumption is needed for the product. Full build, audit of 18,159 declarations and replay of graph (152) passed.
- 9f, sparse query with supplied factor. Refinement.query_spec preserves all inputs, evaluates 4p steps and handles even raw zero pivots. Refinement.query_factor specializes to the original iterate. Refinement.build_and_query includes the builder cost and requires actual stored cells. The complete supplied program costs 4n+39+4p(58n+38m+34q+77) through halt, formerly 8+5n+4p(26+40n+40m+50q). The uniform bound and memory fit use (p+1)(n+m+q+1). Full build, audit of 18,258 declarations and replay of graph (163) passed. Retire the old timing lemma with its last sampled consumer.
- 9f, standalone degree builder. LocalBuilder reads the same input graph as the query, writes all empty edit headers, assembles weighted degrees and adds twice the degree to each shift. It costs 15n+22m+45 from dirty scratch. The full program pays 19n+22m+84+4p(58n+38m+77) through halt, formerly 23+22n+22m+4p(26+40n+40m). The logarithmic width constant is 9. No spectral or degree hypothesis is needed for execution. Full build, audit of 18,333 declarations and replay of graph (166) passed.
- 9f and 11b, UniformCut integration. SparseSolve and SparseChecks use assembled executions, including the precision specialization and the same energy error guarantees for every RHS. The shifted four-vertex path takes at most 5,302 steps and the two-edit chain 4,791 through halt, formerly 3,849 and 3,935. Removed the banked standalone solver, degree and quadratic routines. The sampled builder and residual test still need the banked Laplacian and refinement loop pending 10d and 11c. The audit checks the deterministic clients transitively. Full build, audit of 18,326 declarations and replay of graph (166), RealRAM (152) and UniformCut (308) passed.
- 10a, supply and consumption. RAMLib.Tape.supply proves a compiled Frontier randomized WordRAM law from a length word, through halt, in 6n+7 steps with at most n uniform bit calls. It writes exactly the Boolean words and frames the rest. Bounded fair inputs still cannot give an event mass of one third. RAMLib.Rejection proves prefix dependence, capped path length and exact expected attempts on Frontier's block decoder, even on padded tapes. Kept the ceiling-log decoder because the upstream dyadic interval sampler uses an extra bit on powers of two. Full build, audit of 18,368 declarations and replay of RAMLib (17) passed.
- 10a, adaptive verification. RAMLib.Probability.Conditional proves the conditional union, joint time and success bound, adaptive amplification on the actual reachable histories of OracleComp.iterate and the reused-bit counterexample with ProbComp.expect. Removed the corresponding banked theorems and Amplification. The tree support lemmas are still used by the old sampler and Freivalds. Deterministic clients import the algebraic modules directly to avoid pulling in probabilistic execution. Full build, audit of 18,343 declarations and replay of RAMLib (18) and RealRAM (149) passed.
- 7b and 10a, rejection loop. Algebraic.clog2_spec computes the ceiling logarithm b and power of two in 4b+4 instructions and preserves all other registers and memory. Sampler.draw_spec reads any b bits at the supplied cursor in 7b+4 instructions. Sampler.trials_spec proves exact work u(7b+9)+2 for u attempts, the advanced cursor and the same result as Frontier's decoder on every sufficiently long list. A zero cap exits immediately. The zero-bit singleton and empty target are both supported. Full build, audit of 18,392 declarations and RAMLib replay (21) passed.
- 10a, sampler and retirement. Sampler.executes takes exactly 18+4b+u(7b+9) steps through halt with u≤k, b=⌈log₂ n⌉ and a supplied Boolean list. The previous block cap was 33+22b+k(14+18b). The price includes both output stores. For positive n the expected time is ≤36+18b (formerly 73+58b) and expected reads ≤2b. Sampler.realization, conditional and payoff connect every supported execution to the adaptive Frontier law and signed expectation. Tape.source proves literal word agreement of the separately priced generator. Tests include 3-way rejection, a singleton, zero attempts and exhaustion. Deleted all banked sampler modules and the randomized algorithm record. The generic flat transfer and tree support remain for Freivalds pending 10b. Full build, audit of 18,252 declarations and replay of RAMLib (25) and RealRAM (142) passed.
- 10b, Freivalds law, input conversion and comparison. Reused Frontier's check and toOuterMeasure_mulVec_eq_le for the real ring. The upstream WordRAM implementation targets modular integers and runs all trials. The capped decoder stops on the first counterexample, accepts equal products for all tapes and has false acceptance probability ≤2⁻ᵏ, with at most two rounds on average for unequal products. The Frontier conversion costs 8n+5 per executed round. Squared distance costs at most 10n+7 and vanishes exactly at vector equality. Full build, audit of 18,286 declarations and matrix replay (112) passed.
- 10b, product test loop. FreivaldsTrial composes B then A with Operator.compose and overwrites Bx with Cx. FreivaldsLoop pays at most 27n²+51n+53 per trial and two for the final exit. The cursor moves by exactly n words per executed trial, all three matrices survive and scratch is confined to three vectors. Full build, audit of 18,356 declarations and matrix replay (114) passed.
- 10b, Freivalds through halt. For r ≤ k executed trials the time bound is 20+r(27n²+51n+53) including setup and output, replacing 60(1+k(n²+n+1)). Zero trials take 20 instructions (formerly six). Freivalds.realization covers every supported input, with expected reads ≤2n and expected work ≤20+2(27n²+51n+53) on unequal products. Tests include a mismatch, the empty product and zero trials. Removed duplicate banked dense products, the old verifier, the flat draw instruction and random tree transfer. Full build, audit of 17,933 declarations and replays of MatrixAlgorithms (119) and RealRAM (132) passed.
- 10c and 10e, bisection and machine-independent mathematics. MatrixAlgorithms.Bisection implements Frontier's lowerBound over a real array or unit grid in ≤10⌈log₂ n⌉+5 steps with n positive and a final sentinel. Frame.scratch checks register writes and absence of stores. Separated the real-ticket bins, multigraph update, moment, variance, sampled factor, and conditional expectation arguments from all banked imports. The path price remains a mathematical upper bound pending execution proofs for the new sampling kernels and incidence builder. Full build, audit of 18,005 declarations and replays of RAMLib (26), MatrixAlgorithms (121) and GraphAlgorithms (185) passed.
- 10c, uniform pivot. Pool.Machine.measured reads a ticket in [0,1), bisects the regular grid and replaces the chosen label by the last live label. It returns the removed label and shrinks the pool in ≤10⌈log₂ q⌉+13 steps (formerly 37+37⌈log₂ q⌉) with 2q fitting the word width. Pool.Machine.law proves the exact execution event has volume 1/q for every live vertex, independently of scratch. The remaining banked caller uses the same pure removal and index definitions until 10d. Full build, audit of 18,036 declarations and graph replay (189) passed.
- 10c, weighted pairs. Quantile.Machine.work proves Frontier uniform function complexity with three input vectors and two returned index lists. Setup, cumulative weights, both bisections, headers and halt cost ≤29+n(35+20⌈log₂ n⌉), replacing the banked block price 18+n(58+62⌈log₂ n⌉) which needed a supplied ceiling logarithm. No depth input is needed. Quantile.Machine.law, Elim.ram_update_mean and Elim.from_tapes use actual Frontier executions and exact half-open ticket volumes. Deleted the banked joint law and recurrence. Full build, audit of 18,171 declarations and graph replay (195) passed.
- 10c, clique emission. Clique.measured and Valid.ram_step implement the actual sampled copies, including in-place endpoint replacement and positive-denominator division. Empty stars take 12 instructions, and nonempty stars take ≤28+d(59+20⌈log₂ d⌉). Both fit the existing batchCost envelope. Clique.work includes 10 instructions to initialize from four vectors and one to halt. Regression proofs check two edges of weight 3/4 through halt (≤197) with joint mass 3/64 and an empty batch. The legacy kernels still called by the banked incidence builder remain unchecked in the file ledger until 10d removes those calls. Full build, audit of 18,359 declarations and graph replay (201) passed.
- 10d and 10e, legal paths and probability. Incidence.follow_path derives legality by recursion on distinct live labels and exact ticket cuts. It covers all tape arrays independently of the machine. The finite trial law, directional and stopped matrix bounds, draw tail, raw projected columns and stale-row accounting now use only the mathematical libraries. The stored factor conclusions of CertifiedTrial and LogarithmicSplit still await the native incidence builder. Full build, audit of 18,370 declarations and graph replay (212) passed.
- 10d, append-only storage. RowStorage.deposit_spec extends a row in 11 checked instructions, touching exactly its new label, weight and length addresses. RowAppend.append_spec costs at most 24, ignoring loops. RowScatter.scatter_spec appends a full batch in ≤33d+3 instructions and preserves everything outside the row allocation. Addresses are bounded explicitly in terms of the capacity, with only the previously written prefixes read. Full build, audit of 18,490 declarations and graph replay (215) passed.
- 10d, live row scan. RowScan.readRow_spec pays 7+19h instructions for a row with h historical copies, including discarded neighbors. It returns the ordered labels, weights, live count and pivot sum. RowChecks.stale runs the deleted-neighbor, loop and parallel-edge regression in ≤64 instructions (formerly ≤133). Full build, audit of 18,566 declarations and graph replay (219) passed.
- 10d, projected columns. SamplePacked.output_spec appends one edit for every live copy away from ground and stores twice the pivot at its original index. It proves the forward action agrees with the projected aggregated column, preserves all other pivots, and bounds the new length by the cumulative draws. The live buffer already holds the sum, so there is no additional scan for the denominator. Cost ≤16+17d (formerly ≤20+47d). Full build, audit of 18,696 declarations and graph replay (224) passed.
- 10d, elimination loop. SampleRound.round_spec follows the exact supplied pivot and pair tickets through removal, row scan, column output, mark, sampling and scatter. SampleLoop.loop_spec gives the projected factor and twice the pivots for every tape. With H the initial history and M the live capacity, the loop costs ≤19·potential(H,V)+q·(73+10⌈log₂ q⌉)+2+Δ(batchBudget+88·draws), including exit. This replaces the banked potential coefficient 42 and per-draw increment 245. The layout reserves (n+1)M slots per history row by pointer arithmetic and bounds all accesses. Only written prefixes are read. Full build, audit of 18,905 declarations and graph replay (232) passed.
- 10d, from the original graph. SampleBuild.construct_spec initializes directly from the solver input, split count and raw ticket cells. It pays 67+18n+(m+n)(17+27r) to initialize lengths, flags, live pool, empty table and grounded rows. Zero weights contribute no copies and loops write no incidences. With M=(m+n)r the initial stale-row allowance is ≤38M by the handshake bound. The theorem returns the projected factor in working storage and preserves the entire original problem. Full build, audit of 19,046 declarations and graph replay (239) passed.
- 10d, stored factor. SampleBuilder.builder_spec runs from the original problem and raw tickets to a contiguous Refinement.packed factor immediately after the problem, charging an additional ≤21·draws+7n+53 for pointer reconstruction, copies, five headers and return address. COO.compact_spec now allows tight input packing when enough destination space precedes the values, including adjacent empty arrays. The original problem remains readable. Represents.good transfers the spectral guarantee to the emitted raw factor when the path is accurate, and execution itself needs no success assumption. Full build, audit of 19,164 declarations, matrix replay (121) and graph replay (244) passed.
- 10d and 10e, assembled builder. Machine.work gives Frontier uniform search with an injective raw ticket vector and dimensioned factor output. For U=(n+1)(m+n)r+n+m+r+1 the bound is 600U(1+⌈log₂ U⌉) including halt. Machine.measured uses the actual assembled executions and bounds both the mean and the probability of reaching any positive cap. The path budget before halt is at most fixed + (rate(M)+109)·draws, with M=(m+n)r. Machine.builder_failure and log_builder prove the stored-factor bounds for all right-hand sides, keeping the explicit split and spectral hypotheses. The empty regression returns an empty factor through halt in ≤123 instructions. For n=3, m=2 and r=2 the expected cost including halt is ≤27,915 (formerly ≤37,195 for the block). The legacy builder files still reachable from UniformCut and their ledger entries remain for removal with 11c. Full build, audit of 19,254 declarations and graph replay (250) passed.
- 11c, residual checker and threshold. Refinement.verify_spec uses the shifted operator, squared distance and a non-strict comparison. It returns the vector and verdict with no accuracy premise in ≤27n+38m+59 instructions. TargetBuilder saves the threshold above the working vectors for seven extra instructions, reusing the ticket length cell on input. The raw dimensions fix the ticket count and targetEnc proves unique decoding. Construct, packed conversion and query now expose their memory boundaries directly. Full build, audit of 19,331 declarations and graph replay (256) passed.
- 11c, sampled solves through halt. TargetSolve proves both the unverified candidate and the checked pair on every tape, including preservation of the original problem and packed factor. Both programs charge the construction budget plus 4n+39+4p(58n+38m+34·draws+77) through halt. Verification adds 66+27n+38m (formerly 30+32n+40m). TargetWork gives pathwise executions and uniform search with worst-case bound 1000·S(1+⌈log₂ S⌉) at width 12(log₂ S+1) rounded down inside the parentheses, S=(1+p)U. RAMLib.Algebraic.search_work generalizes the proof from one run at the width threshold via widening. Full build, audit of 19,360 declarations and replays of RAMLib (27) and GraphAlgorithms (260) passed.
- 11c, UniformCut. SampledSolve preserves the path perturbation identity and proves a uniform Frontier search bound. CheckedAlgorithm returns a vector and a flag equivalent to SDD.Passes for every input, including bad paths. CheckedTrial bounds actual steps through halt, proves absolute error on acceptance and handles the simultaneous event over all eligible right-hand sides. NearLinearTrial and PaperSolve retain both the spectral and work tails, the 2/k bound without independence, and the original precision schedules and hypotheses. Expected work remains ≤16,000,000(m+n+1)h³(h+p) with h=1+⌈log₂(m+n)⌉+⌈log₂ k⌉. The singleton costs ≤2,182 through halt (formerly 1,502). The chain trial mean allowance drops from 29,999,394 to 22,323,967, and the 1/4 failure test now uses 178,591,736 plus 223. Its logarithmic split bound drops from 28,765,144,304 to 22,449,020,158. Audit now excludes legacy dependencies throughout UniformCut. Full build, audit of 19,351 declarations and UniformCut replay (328) passed.
- 10d and 12c, graph retirement. The shared populateFrom loop and clearAt give ordinary split rows in ≤9+12n+m(14+27r) from array pointers, in addition to the grounded application. RowStep.advance_spec applies a chosen pivot without any factor or pool. With h stored and d live neighbors, it uses two length-d prefixes and ≤29+19h+33d+batchCost(d) instructions. Removed all 30 banked graph files, and the orphaned RealRAM.Realization composition layer superseded by RAMLib. Graph.Relative and Graph.Sparsifies preserve the two abstract contracts independently of any machine. Exact.lap_relative covers every representative of a compatible system at every nonnegative tolerance. Sparsification had no baseline implementation. The concrete cap is tracked in 10f. Full build, audit of 18,514 declarations and kernel replay of GraphAlgorithms (263), RealRAM (42) and UniformCut (329) passed.
- 10f, exact sparsification. GraphAlgorithms.Coalesce.compress uses one scatter into an n² table indexed by unordered pairs, then returns packed triples and the vertex count. It merges parallel edges in both orientations, removes loops and zero weights, preserves all energies and returns z ≤ min(m,n(n−1)/2) edges. Runtime ≤52+20n²+17m+14z including halt, with Frontier uniform function complexity and the input preserved. This implements the original parameterized contract for caps at least this large. It does not assert a subquadratic cap for general dense simple graphs. The four-edge regression returns one edge of weight five in ≤214 instructions. Full build, audit of 18,726 declarations and graph replay (273) passed.
- 11d, probe medians. MatrixAlgorithms.Tournament.batch reads a rectangular real table, reuses sorting scratch between rows and returns the complete median vector. The upper median agrees with the reference under ties and empty rows give zero. With m edges and q probes the cost including halt is ≤16+m(25+59q+19q⌊log₂ q⌋). MedianBatch.lean connects this execution to Metered.batch, Work.medianCost and Tape.estimate for every supplied sample table. Probe generation is separate. Full build, audit of 18,821 declarations and replays of MatrixAlgorithms (124) and UniformCut (333) passed.
- 11d, pricing. TestStream through PriceWork take a distribution, t tests, m raw capacities and z membership pairs. The program reaccumulates test capacities, computes each coefficient with checked division and singleton handling, applies the transpose and mixes with the uniform vector. The result equals Metered.pricePass on every stream in exactly 4t+13m+48z+56 instructions through halt, including the repeated setup. The controller's distribution and owner lookups are separate inputs at this boundary. The previous accumulation_time only covers scatter of supplied increments. Full build, audit of 19,018 declarations and UniformCut replay (339) passed.
- 11d, fast branch. MatrixAlgorithms.MedianTail handles nonempty rows and moves the trailing tagged arguments after the medians, charging both copies. TestScores, TestStep and TestWork implement the measured fast update as one program, including sorting, sketching, recomputing coefficients, sparse product, guarded reciprocal of K² and multiplicative weights. FastWork.measured_time returns exactly the weights retained by MatchTurn.move. The schedule has at least one probe. With t tests, m edges and z memberships, the bound is 27t+49m+62z+59·medianCost+131 including halt. Input consists of the raw sample table, K, weights and static stream. The no-edge check retains weight seven even when K=0. Full build, audit of 19,153 declarations and replays of MatrixAlgorithms (125) and UniformCut (344) passed.
- 11d, ordered sweep implementation. GraphAlgorithms.Sweep.ordered_work gives uniform search for the first strict break meeting a supplied expansion bound, with an empty indicator if none qualify. The upper sign has priority, followed by the lower sign, with exact halves in the latter. One sort and the shared prefixCosts pass suffice. The loaded scalar occupies the future output length cell. The time bound including halt is 109n+41m+19n⌊log₂ n⌋+62. Full build, audit of 19,222 declarations and graph replay (277) passed.
- 11d, slow branch. FirstOrder, FirstGrid and FirstChoice prove that sorting the squared event keys in descending order on each sign selects exactly the first qualifying strict break in the order of First. This includes ties, an empty result and the 50/50 case. FirstReplay.slow_work exports uniform function complexity. slow_time returns the indicator of precisely Metered.slow's list in ≤109n+41m+19n⌊log₂ n⌋+62 instructions including halt for positive n and m≤n². The threshold is a supplied scalar. This does not assume unit-cost real log or square root. Full build, audit of 19,286 declarations and UniformCut replay (352) passed.
- 11d, controller calls. Vector.normalize and Distribution.priceFromWeights compute the test distribution and plan prices together, costing ≤18t+13m+48z+71 through halt. Game.verified puts the original probability, solver counts and block prices on the same rounded draws and live states as Game.Calls. At each active slot one pricing run and one postprocessing run return precisely the prescribed prices and the next incumbent or weights. Inactive slots cost zero. The instruction total for these runs is ≤640000(3d+c+4)²(n+m)(bits(n)^d)^5 on every tape. The width also suffices for every word of the fast update. This is the sum for supplied frames, excluding the outer controller, routing, logarithmic parameters, incidence stream production and solves. Full build, audit of 19,387 declarations and replays of MatrixAlgorithms (126) and UniformCut (358) passed.
- 11d, power iteration. Electrical.Power.program constructs and inverts the shifted matrix once, applies it successively and returns the first qualifying nonzero vector with energy at most its squared norm or the last iterate on exhaustion, the hit bit and the number of solves. Tape.first_time agrees with Tape.power and hitIndex for every valid plan and supplied start, including misses. With u reached solves the bound through halt is 48n³+27n²+47n+62m+106+u(14n²+29n+71). Equality on the two-vertex regression stops at u=1 of nine within 939 instructions. This dense implementation gives an unconditional execution bound separate from the paper's sparse solver price assumption. Full build, audit of 19,557 declarations and replays of GraphAlgorithms (285) and UniformCut (372) passed.
- 11d, solve the probes. Electrical.Probe.work gives uniform function complexity from raw rates, q positive rows of probe values and capacities. The batch builds one shifted inverse, multiplies all q rows and returns the m by q sample table, including guarded division and absolute value. Tape.samples_time identifies it entrywise with the original samples via symmetry and the plan's resolvent. The bound including halt is 48n³+27n²+33n+62m+4qn+20qn²+31mq+124. The width covers the input, inverse scratch, solved rows, multiplication counter and all outputs. Full build, audit of 19,763 declarations and replays of GraphAlgorithms (291) and UniformCut (379) passed.
- 11d, exact route. Game.verified now also returns Game.Exact at sufficient word width. For N slots and precision r the two postprocessing runs cost the previous bound, plus at most N times (Power.time n m (6r)+Probe.time n m (72r)+2) to compute the exact solver outputs. Idle slots do nothing and hits pay for the reached power solves only. Each call has a Frontier execution through halt with the inputs tied to the same live state, draw and plan. These are separately initialized calls. The exact route has no near-linear solver claim. Full build, audit of 19,796 declarations and UniformCut replay (381) passed.
- 11d, original-capacity selection. Cut.contestWork evaluates the two indicators on a shared edge list and returns the better indicator, preferring the candidate on ties. The second score reuses the first buffer and both tagged copies are paid. RAM.reference keeps the original probability and both approximation guarantees and adds Compared on every completed tape. Input includes both membership vectors. Cost through halt ≤34m+26n+81. The path check returns vertex zero on a tie with vertex three within 287 instructions. Full build, audit of 19,900 declarations and replays of GraphAlgorithms (295) and UniformCut (384) passed.
- 11d, membership generation. SparseTests.Owners.work and build take endpoint arrays and a table indexed by level and vertex, with q as the absent owner. The program returns both packed arrays used by the test stream, in order, for any owner table. With k levels and z emitted entries, z ≤ m(1+2k) and the bound is 34m(k+1)+7z+38 through halt including compaction. Equal owners, a missing label and a loop are covered in a six-entry test within 284 instructions. The hierarchy remains an input. Full build, audit of 20,139 declarations and UniformCut replay (394) passed.
- 11d, singleton policy. RAM.reference now also exhibits Game.SingletonCalls over the same outputs as Tape.Produced. The per-tape bound for the reached programs is 640000(43+c)²(n+m)n^65 plus N·exactCost at the specified precision. No sparse solver price or routing hypothesis is added. The updated UniformCut guide distinguishes machine executions from block costs. The engine's state-to-plan map is an arbitrary function with a mathematical validity witness. The construction also uses real logarithms, square roots and ideal draws. No instruction bound follows for generating those plans and parameters, the owner hierarchy, or transferring frames between calls. The results concern actual individual executions and their sum, with a separate checked solver theorem and its original conditional assumptions. Full build, audit of 20,156 declarations and UniformCut replay (395) passed.
- 12a, shared rational semantics for the next applications. RAMLib.Algebraic.Rational uses Frontier Program.Map for structured executions and reinterprets assembled instructions over ordered ℚ. Literals, mixed tags, overflow, invalid addresses, PC bounds and zero division agree in both fields. agreement covers faults as well as continuations and halts. slice_iff proves the same output and exact cost in both directions. specialize and function transport Frontier uniform logarithmic-width search and function theorems with explicit input and output equalities and the original fitting-width obligations. The old rational interpreter still has wire clients pending 12b. Full build, audit of 20,277 declarations and RAMLib replay (31) passed.
- 12a, dense rational algorithms. Dense.flat, Table and Square, the dimensions, row-major encodings and right-hand-side records now serve both fields. MatrixAlgorithms.Rational transfers total inversion, rank tests, solves and paired solves, including singular behavior, at their original machine bounds. Discrepancy.DenseRAM uses rational inputs and outputs for packed row tests and grid interpolation. Both right-hand sides share one elimination. Full build, audit of 20,293 declarations and replays of MatrixAlgorithms (131), GraphAlgorithms (295), Discrepancy (112) and UniformCut (395) passed.
- 7c/12a, shared vector slices. RAMLib.Algebraic.Vector proves the length-prefix layout, concatenation split, slice reading and return rule once across fields and register counts. Real matrix vectors and rational specialization reuse it. Full build, audit of 20,296 declarations and replays of RAMLib (32) and MatrixAlgorithms (132) passed.
- 11e, sweep and trial selection. SC.Scores.work verifies a single rational program from two dimensions and three raw arrays. It handles all ordered weights and all trial scores. The bound through halt is 21+12n+m(17+21n+18n³). Equal ratios favor the lower threshold within a row and the earlier trial between rows. No positive demand returns all zeros. The backward output scan uses one additional cell. The 1,189-instruction regression covers both tie rules. Scores.repeat_run and trial_success recover the selected cut and original probability bound for supplied score rows matching the sampler on each tape. Score generation and free-cut search remain separate obligations. Full build, audit of 20,588 declarations and NonuniformCut replay (101) passed.
- 11e, free cuts. Component.work handles arbitrary rational ordered matrices and returns the exact first qualifying component. The zero vector characterizes failure via selected_empty. The program reuses a single scratch row, grows in place, scans each reached component for crossing sums, and exits on the first hit. The through-halt bound is 19n⁴+18n³+10n²+38n+24. Examples include a reversed edge, a failed first seed with two later qualifying seeds and the empty graph. Full build, audit of 20,770 declarations and NonuniformCut replay (124) passed.
- 11e, finite randomness. Tapes.supply_arrays produces m independent, contiguous trial arrays on Frontier WordRAM. A budget k at least their total length allows an unused suffix. The program uses single-bit queries, at most k of them, and 6k+7 instructions including halt. Tapes.reduction combines the free-cut execution and the original conditional SolverPoint theorem with this distribution and selection on the exact score rows. The nonfree case can take k = m·bitBound(n,b), with b bounding the solver entries. No bit-size hypothesis on the original graph implies such a bound on the external solver output. These are separate calls, without a claim of computing the scores or moving the data between machines. Full build, audit of 20,794 declarations and NonuniformCut replay (128) passed.
- 11e, compressed frequencies. Compressed.work computes the weighted midrange from entry indices, mesh size and inner means using no stored sets. The proof splits each ball among tied entries. Its cost for one vertex and scale is at most 16n²+21n+14 through halt, with grid positions in field cells. Compressed.fast_run specializes the result to the arrays used in fastScore. Includes an example with 16-bit addresses and 10^80 grid positions, simultaneous entries and a late vertex. Computing those arrays is separate. Full build, audit of 20,945 declarations and NonuniformCut replay (136) passed.
- 7b/11e, rounding arithmetic. IntegerSearch uses doubling and halving on seven caller-chosen registers. ceil_spec returns the natural ceiling in a field cell in 7 steps for zero output and 11·clog₂(output)+11 otherwise. sqrt_spec on a natural field input returns its integer square root in 11·clog₂(output+1)+10 steps. Both costs are exact for the block. The proofs use no rounding opcode or word-sized output assumption. Full build, audit of 21,035 declarations and RAMLib replay (36) passed.
- 11e, complete per-scale evaluation. MeshRAM.work computes fastScore directly from the vertex, radius, distance matrix and projected vector. Setup maximizes total quotients and takes one ceiling, then two working rows hold entry positions and inner means. Through halt the bound is 39n²+57n+43+11·clog₂(mesh)+11n·max(clog₂(entry)). Width depends only on n². No positivity assumption is required, even for empty inner balls. The 10^80+1 mesh regression costs at most 12,335 instructions with 32-bit addresses. Full build, audit of 21,235 declarations and NonuniformCut replay (149) passed.
- 12a/11e, rational denominator. Denominator.work computes the reduced denominator from one ordinary field cell. Its accumulator times the current denominator stays equal to the original denominator. Nearest integer remainders preserve the reduced denominator and every inversion cuts it at least in half. For b = clog₂(max(ceil |x|, den x)), at most 26(b+1)² rational RAM instructions including halt suffice. The operation count is separate from bit complexity. Full build, audit of 21,322 declarations and RAMLib replay (41) passed.
- 11e, scale weights. WeightRAM.work realizes scaleWeight on a single rational cell, including denominator extraction, integer square root, and division. For q=a/b in lowest terms the bound through halt is 44(1+clog₂(|a|b+1))². The example on 17/29 proves the returned cell is 22/29 within 534 instructions. Full build, audit of 21,343 declarations and NonuniformCut replay (157) passed.
- 7b, register preservation. Frame.saved checks a single preserved register across stores and nested loops with a decidable scan over Frontier operations. Moved this proof from component search to RAMLib for reuse in rational vector generation. Full build, audit of 21,343 declarations and kernel replay of RAMLib (41) and NonuniformCut (157) passed.
- 11e, rational squares. Digits.work reads one rational and writes the exact length-prefixed coefficient vector of Eliminate.squareVector in its original order. Repeated ceiling and subtraction extract the base-four digits. Termination tests the quotient, including an immediate exit for zero. Time through halt is at most 90(1+clog₂(|a|b+1))² for q=a/b. On 3/2, the program returns [1/2,1/2,1] within 227 instructions. Full build, audit of 21,454 declarations and NonuniformCut replay (164) passed.
- 7b/8a, shared in-place tabulation. RAMLib.Algebraic.Tabulate generalizes the real matrix update loop to arbitrary algebraic fields, register assignments and protected registers. MatrixAlgorithms now uses it for the original programs and costs, including the write confinement theorem. The same rule supports rational outer products. Full build, audit of 21,483 declarations and kernel replay of RAMLib (42), MatrixAlgorithms (133) and GraphAlgorithms (297) passed.
- 11e, Gram factorization. GramRAM.work computes the full ordered SC.factor, with one output row per sign in the sampler. The input consists of n, the entry bit bound b and the matrix. GramRAM.symmetric uses the existing minor-growth proof. No PSD assumption is needed to run, and factor_correct gives the Gram identity for PSD inputs. With k=2·minorBits(n,b)+1 the through-halt budget is 31+n(16n²+36kn+9n+90(2k+1)²+24). It includes calculating the space bound, copying each column, exact reciprocal decomposition, stack writes, in-place residuals and output headers. A rank-deficient 3×3 example tests an eliminated row and repeated coordinates. Full build, audit of 21,729 declarations and NonuniformCut replay (179) passed.
- 7a/7c, subroutine registers. Registers.rename uses Frontier Program.Code.map and Exec.map, following WordRAM.Call. GenericRAM tests preserve both true and false outcomes and the partial operation equation includes faults. Registers.realizes transports the postcondition and frame to any injective register embedding with shared memory, at unchanged assembled size and execution time. Full build, audit of 21,777 declarations and RAMLib replay (43) passed.
- 11e, ordered scale generation. Radii.work takes an ordinary square matrix and returns precisely rationalScales in the order used by unpack. The existing greedy proof now exposes that every scale comes from a distance. Together with coverage and separation this identifies the minimum from each scan, including ties at eight times the preceding scale. For m ≤ n² radii the budget through halt is 19+12n²+m(12n²+10). Empty inputs, duplicates, negatives and exact boundary entries are checked. Full build, audit of 21,898 declarations and NonuniformCut replay (186) passed.
- 11e, distances and first sign projection. Project.work consumes the factor table and ordinary Boolean word vector. The same summation loop handles the projected row and the ordered squared distances. Separate block contracts allow sharing the distances. The combined bound with m coordinates is 21+n(14m+9)+n²(15m+9) through halt. The two-coordinate example returns [1,−4,0,13,13,0] in at most 251 instructions. Empty matrix dimensions are covered. Full build, audit of 22,041 declarations and NonuniformCut replay (193) passed.
- 11e, repeated grid queries. MeshRAM.call reuses the distance matrix and projected vector, reading the vertex and radius from registers. MeshRAM.evaluate_spec proves that memory changes are confined to the two working rows. The standalone program shares the evaluator and retains its through-halt bound. Full build, audit of 22,055 declarations and NonuniformCut replay (194) passed.
- 11e, second projection. TrialRAM.tape_row computes the entire fastSampler score vector from the projected row, distances, radii and second sign block. TrialRAM.from_tape identifies both tape slices with unpack. The inner charge includes the complete weight and grid calls. For m scales it takes at most 3+n(9+m(P+4)) instructions as a block, P the maximum TrialRAM.cost over vertices and scales. The bound holds for every tape. Both signs, zero scales and the original path example are checked. Full build, audit of 22,193 declarations and NonuniformCut replay (204) passed.
- 7b/8a, shared memory copy. Tabulate.copy_spec moves tagged field or word data with a footprint, register frame and forward overlap rule in 7n+3 instructions. The matrix copy theorem now uses this same proof and retains its original cost. Full build, audit of 22,195 declarations and replay of RAMLib (44) and MatrixAlgorithms (134) passed.
- 11e, batch input and factorization. BatchRAM.factorize_spec protects the raw C, D and bit tape during Gram elimination, with a paid copy of the L-cell tail and no duplicate factor. The input prefix contains n, the entry bit bound and the Gram matrix. Only lengths, a trial count and raw data follow. The transposed factor returned in memory exposes its actual dimension and leaves the two grid rows free. Full build, audit of 22,368 declarations and NonuniformCut replay (212) passed.
- 11e, shared preprocessing. BatchRAM.prepare_spec composes the factorization with the distance and scale programs. The time is factorCost+23+Project.distCost+Radii.cost, including all argument setup and saving the computed scale count. Ready.keep identifies the intervals that survive projection and grid queries. Full build, audit of 22,472 declarations and NonuniformCut replay (216) passed.
- 11e, rounding execution. BatchRAM.execute returns the indicator of fromBits through halt in one program. It computes both sign addresses and every score, preserves completed rows, then uses the common Scores.selectOutput with the original tie and empty rules. BatchRAM.time expresses the full charge in n, the pivot digit limit, tail length, factor dimension, scale count, peak arithmetic cost and trial count. The setup subtotal above includes 23 instructions for pointer installation and argument handling. Full build, audit of 22,561 declarations and NonuniformCut replay (222) passed.
- 11e, uniform rounding. BatchRAM.work proves Frontier uniform function complexity for raw Gram inputs. With m trials, k supplied bits and entry heights ≤ 2^b, put U=n+2·minorBits(n,b)+1+8b+30+m+k. The polynomial bound is 2000(U+1)^6 through halt, with logarithmic word factor 11. BatchHeight and BatchScale bound the radii, mesh and grid indices from the Gram identity. No intermediate bit heights are input. A three-vertex example includes one failed row, one successful row, an unused suffix and a separate empty batch. Full build, audit of 22,632 declarations and NonuniformCut replay (228) passed.
- 11e complete. Tapes.trial_success and Tapes.reduction connect the random WordRAM source directly to BatchRAM on the raw generated words. Tapes.Certified covers all paths including failed trials, transfers the exact finite probability through Frontier support and recovers success ≥ 1−2^(−t) with the same conditional SolverPoint and bitBound assumptions. Removed the temporary supplied-score probability wrapper. The component check, fair-bit source and rounding are separately initialized programs. No SDP solver, inter-machine transfer cost or bound on the external solution height in the original graph size is claimed. Full build, audit of 22,634 declarations and NonuniformCut replay (228) passed.
- 7a/12a, structured rational calls. RAMLib.reflect_map reflects executions through a map of states using Frontier Program.Code.map and partial operation and test agreement. Rational.reflectExec and reflectWithin produce the full rational post-state of a real block started on cast rational memory, with the same instruction count. This supports nested calls without the standalone initialization or halt. Full build, audit of 22,639 declarations and RAMLib kernel replay (46) passed.
- 7b/11g, shared arrays. Moved NonuniformCut’s ArrayAt and interval preservation rule into RAMLib.Algebraic.Region for arbitrary field models and register counts. The original one-past address check remains in the representation. Full build, audit of 22,639 declarations and replay of RAMLib (47) and NonuniformCut (229) passed.
- 8c/9d/12a, rational matrix calls. MatrixAlgorithms.Rational.rank_call, inverse_call and product_call accept existing rational arrays, can reuse scratch between subroutine calls and prove memory preservation. They specialize the checked real implementations via rational execution reflection, with the same singular behavior. A rectangular product, including pointer setup, costs 4mk+20mkn+10. Full build, audit of 22,653 declarations and MatrixAlgorithms kernel replay (139) passed.
- 11g, row packing and tests. RowSelect.log_eq recovers the original test log from the selected set in row order. BasisPack copies just the new row after the accepted prefix, at 7d+5 instructions per attempt. BasisRank uses one scratch interval and runs the original Gram decision at 6+rankTime(k,d) for k tentative rows. Both bounds include addressing. Full build, audit of 22,760 declarations and Discrepancy replay (127) passed.
- 7b, output composition. Generalized joinSlices from 24-register real programs to arbitrary cell types next to splitCells in RAMLib.Algebraic.Vector. The same theorem now combines returned arrays over rationals. Full build, audit of 22,760 declarations and replay of RAMLib (47), MatrixAlgorithms (139), GraphAlgorithms (298) and UniformCut (398) passed.
- 8a/11g, variable-size table output. Dense.Backfill.spec installs the dimensions and cell count immediately before a computed table in seven instructions and returns its pointer. NonuniformCut uses the common implementation for its factor table at the original cost. Full build, audit of 22,785 declarations and kernel replay of MatrixAlgorithms (140) and NonuniformCut (230) passed.
- 11g, row selection. `RowSelect.RAM.work` includes the tentative row copy, rank test, conditional count, membership write, both outputs and halt. The log follows from the output mask. Tests include zero dimensions and dependent rows (6,349 instructions). Full build, audit of 22,905 declarations and Discrepancy replay (136 modules) passed.
- 11g, weighted projection. `RowSelect.RAM.project_work` runs on a length-prefixed weight vector and original matrix. The bound through halt is at most 500 times `n(n+1)²(n+d+1)+(n+1)d²+d+1`. The width proof includes all products and intermediate arrays. `ProjectChecks` covers a dependent row, empty basis, zero weight and a nontrivial weighted projection. Full build, audit of 23,136 declarations and Discrepancy replay (149 modules) passed.
- 7c/11g, rational constants. Generalized the scale enumerator's instruction proof to `RAMLib.Algebraic.Rational.exec_literal` for any register count and rational. The enumerator and the column acceptance threshold use this rule. Full build and audit of 23,136 declarations passed, with RAMLib (47 modules) and NonuniformCut (230) replayed.
- 11g, `Rows` and `ColumnScan` remain pure. `RowSelect.RAM.Columns.run_spec` uses the projector and both products, checks kernel membership by the sum of squared residuals, tests both inequalities exactly, stops on the first success and divides by the maximum absolute coordinate. The bound counts precisely the attempted columns and the returned coordinates, including zero on failure. Full build, audit of 23,340 declarations and Discrepancy replay (161 modules) passed.
- 11g, `RowSelect.RAM.Columns.execute` charges the complete path including the two extra products, writing the normalized vector and halt. `Columns.work` bounds this by 700 times `n(n+1)²(n+d+1)+(n+1)d²+d+d³+1`. `ColumnChecks` covers empty, dependent, zero weight, exact threshold, normalization and failure with all columns tried. The dependent two-row example has a 2,722 instruction budget. Full build and audit of 23,457 declarations passed, Discrepancy replayed 167 modules.
- 11g, `Gaussian.Exact.RAM.find_spec` checks a complete first column in at most 17m+6 instructions. `missing` and `pivot_identity` justify the all-zero and nonzero cases. The machine can retain the last nonzero row because the signed identity holds for any valid pivot. Division on pairs is guarded by the positive sum of squares. Full build and audit of 23,577 declarations passed, Discrepancy replayed 174 modules.
- 11g, `Gaussian.Exact.RAM.minor_spec` fills a complete n by n minor in 48n²+13 instructions including pointer exchange. The one-entry proof uses the original `succAbove` convention and nonzero denominator. Separate real and imaginary arrays remain readable throughout. Full build, audit of 23,669 declarations and replay of 181 Discrepancy modules passed.
- 11g, `Gaussian.Exact.RAM.execute` returns both components of `evaluate` for every dimension (including zero) in at most 16n³+35n+17 through halt. No pivot promise or extra input is required. The callable `det_spec` also protects surrounding memory and caller registers. Tests cover empty, singular, multiple pivots and a row swap. Full build, audit of 23,749 declarations and replay of 186 Discrepancy modules passed.
- 11g, `Sampling.samples_work` constructs every shift and the two ordered sample vectors, with no supplied determinant data. The bound through halt is (n+1)(16n³+21n²+35n+25)+26. Verified zero dimension, Hermitian and general complex samples, including a 947-instruction example. Full build, audit of 23,952 declarations and replay of 197 Discrepancy modules passed.
- 8d/11g, `MatrixAlgorithms.Rational.pair_call` reflects the paired real solver on inputs constructed earlier in the run. It recovers the two adjacent solution vectors, the exact instruction charge and the preserved memory outside scratch. Full build and audit of 23,953 declarations passed, MatrixAlgorithms replayed 141 modules.
- 11g, `Interpolation.coefficients_work` charges all samples, generation of the grid by consecutive powers, relocating both vectors and the shared solve through halt. `execute` costs at most 16n⁴+85n³+257n²+372n+300. The complex swap example costs at most 3,008. Full build and audit of 24,072 declarations passed, Discrepancy replayed 205 modules.
- 11g, `Translation.scale_eq` and `psd_eq` recover both reference predicates from cached coefficients. Mathlib's scalar-shift identity and Taylor coefficients reduce each test to a triangular sum. `weight_next` proves the positive-denominator recurrence even at the zero shift. Full build and audit of 24,096 declarations passed, Discrepancy replayed 207 modules.
- 11g, `Translate.build_spec` installs the two arrays produced by `Interpolation.program`. `query_spec` computes the exact `scaleTest A q` on them within 17n²+49n+37 instructions per call. Both coefficient arrays and the caller's search registers survive every query. Full build and audit of 24,201 declarations passed, Discrepancy replayed 214 modules.
- 11g, `Translate.psd_work` and `decides` include input negation and a cached test at zero. The exact Boolean has a bound of 16n⁴+85n³+290n²+421n+359 through halt, with the equivalence to positive semidefiniteness conditional on Hermiticity. Full build and audit of 24,236 declarations passed, Discrepancy replayed 217 modules.
- 11g, `Dyadic.execute` computes the original `search` through halt. It derives the trace from the cached polynomial, extracts the reduced numerator and denominator, doubles to the radius and halves exactly `2H+7` times. For trace height H, work is O((n²+H+1)²), with width depending only on n. `approximates` retains the nonzero PSD hypotheses. Full build and audit of 24,317 declarations passed, Discrepancy replayed 234 modules.
- 11g, `doubled_inverse` proves the doubled real action has exactly the same inverse as `Exact.inverse` in all four quadrants. The reverse argument uses the first block column of an arbitrary right inverse, so singular inputs are covered. Full build and audit of 24,344 declarations passed, Discrepancy replayed 237 modules.
- 11g, `Double.execute` and `inverse_work` charge the doubled layout, signed quadrants, one rational Gauss–Jordan inverse, two strided extraction passes and halt. All dimensions including zero cost at most 384n³+204n²+46n+46. `RealifyChecks` tests swaps, signs and a singular input. Full build and audit of 24,482 declarations passed, Discrepancy replayed 246 modules.
- 11h, `Input.direction_run` realizes both velocity blocks of the unique projected branch. The input is the ordered rational Jacobian, diagonal weights and symmetric cost, with dimensions. Each complete call costs at most 11,900(B+1)⁴, excluding formation of these data. Full build and audit of 24,500 declarations passed, Discrepancy replayed 248 modules.
- 11h, `Halving.prefix_work` and `search_work` implement both loops from the budget, initial potential and all ordered tagged potential lists. Both decrease thresholds are computed on the machine. The charge is 23+11 levels+15 tests through halt. The 75-step example stops at equality with a nonempty suffix. Full build and audit of 24,706 declarations passed, Discrepancy replayed 258 modules.
- 11h, `Input.search_calls` and `round_calls` give the original signing guarantee with a chain of through-halt stop and halving executions. Every returned position determines the actual successor even on ties. `path` gives at most 29 checks+11 scales+15 tests using the actual counts. This charges ordered potential selection and active-dimension checks, excluding generation of the state and potential data. Full build and audit of 24,772 declarations passed, Discrepancy replayed 264 modules.
- 7c/11h, `IntegerSearch.floor_spec` computes the signed floor by two natural ceiling searches. Frontier has no floor instruction. A magnitude bound n costs at most 22 clog₂(n+1)+25 instructions in the ordered field, with no conversion to a word. Full build and audit of 24,782 declarations passed, RAMLib replayed 48 modules.
- 11h, `Motion.move_work` charges exponentiation, quadratic curvature, both signed floors, stores and halt. `Input.move_calls` applies this to both orientations at every visited active state. Each pair costs at most 96+136k+44 clog₂(B+7) at level k. `MoveChecks` covers both directions of a half-grid tie. Full build and audit of 24,912 declarations passed, Discrepancy replayed 275 modules.
- 11h, `Near.find_work` computes the first strictly eligible active position and sign, costing at most 22+4k+13i through halt after i inspections. `Input.freeze_call` matches the shrinking state’s enumeration. Tests include equality, ties between eligible positions, no hit and empty data. Full build and audit of 25,039 declarations passed, Discrepancy replayed 283 modules.
- 11h, `Input.round_calls` combines the signing guarantee with the full schedule of verified calls on their own operands. `path` charges 29 checks+11 scales+15 tests+j P with P covering each update’s scan, freeze and both motions at every level. `roundTime B` is bounded by 700000029(B+1)⁷⁰. Full build and audit of 25,054 declarations passed, Discrepancy replayed 285 modules.

  Scope of 11h at 49da1e9 is a count on `StepCount.Machine`, whose generator and potential are arbitrary functions. The analytic `State` uses changing index types and a reconstruction function. The projected direction uses certified support and rational representatives obtained by choice. A single RAM signing theorem from raw matrices would additionally require an effective construction of supports and slopes, the weight, Jacobian and energy arrays, potential evaluation, routing and reconstruction. None of that work is charged by this sum of executions or included implicitly in a raw matrix encoding. The original analytic results, hypotheses, counts and exact arithmetic checks remain.
- 12a, shared vector pairs. `MatrixAlgorithms.Rational.dot_call` accepts arbitrary pointers and preserves all memory. `dot_time` and `dot_work` transfer the assembled dot product on the two length-prefixed vectors over ℚ, at most 9n+11 through halt including setup and the output store. The old 12n+6 used prearranged banks and a different step model. Full build, audit of 25,070 declarations and MatrixAlgorithms replay (142) passed.
- 12b, `BitComplexity` replaces the existential tape motion relation by `Turing.MultiTapeTM.runFrom` from `Cfg.init`. The finite transition table consumes the real input stream and keeps six work tapes. `Stack.two` and `Bit.follows` give every physical action. `tapeDot` retains 146(n+1)(b+clog₂(n+2))² ticks to halted positive and negative accumulators. `sameDot` links the result to the Frontier rational call. Retained the original shift/add invariant, fixed-width injectivity, subset bounds and unreduced fraction growth, all independent of banked state. Old wire clients alone still use the old tape operations and rational dot lemma. Full build, audit of 25,311 declarations and replays of BitComplexity (43) and RealRAM (47) passed.
- 12b, `Wire.compile` is a deterministic binary CSLib machine with three work tapes. It loads the read-only input, executes the fixed finite routing and arithmetic control, emits the encoded result, then halts. `Certificate` recovers the original scan log, growth and structural bounds, with 4|input|+2|output|+4 additional ticks for standard I/O. `Proc.computes` uses CSLib’s `ComputesInTimeAndSpace` and Frontier’s tape-space lemma. Deleted the auxiliary tape datatype, `Execute`, `Native`, the inductive tape semantics and `PhaseTwoSmoke` runner. All three former smoke cases have compiled execution proofs. The remaining banked source translation still awaits replacement. Full build, audit of 25,157 declarations and replays of BitComplexity (58) and RealRAM (56) passed.
- 12b, `Wire.RAM` computes word quotient and remainder by a unary counter. It uses a tagged cell with redundant signed fraction components. `scalar_eq` and `compare_eq` cover each successful rational operation and test, including conversion, negation and division. Literal decoding works for all rational constants. Tests exercise carry, the 14/15 unreduced quotient and comparison with one. Full build and audit of 25,277 declarations passed, BitComplexity replayed 64 modules.
- 12b, `Wire.RAM.decode` reads a pair of finite dictionaries of tagged cells, with word zero on a miss. The `List.lookup` fold permits arbitrary duplicate keys, so each write costs an actual encoded prepend. `update_eq` and `test_eq` link the compiled routines to Frontier’s operations and conditions on successful evaluations. Full build, audit of 25,334 declarations and BitComplexity replay (69) passed.
- 12b, `Wire.RAM.transfer` and `table_time` simulate any successful rational program including arbitrary jumps, loops and halt, with exact final register file, memory, returned value and a real execution witness. The initial table size bound admits duplicate keys. Preparation, dispatch and extraction are charged, along with standard tape I/O. The source step count bounds the trace but is never a machine input. No fault-handling theorem is claimed for this compiler. Full build and audit of 25,407 declarations passed, BitComplexity replayed 75 modules.
- 12b, `compiledDot` and `twoMachines` start the generic compiler on raw length-prefixed integer arrays. The tapes build both dictionaries and follow the returned pointer. With N=2(n+1)(n+6+2^b)+1 bits the bound is twice the budget for 9n+11 dispatches plus 4N+4. The signed stream retains its separate 146 bound. The three `WireChecks` include explicit compiled division, comparison and final denominator 15. Removed the banked rational semantics, source translation and remaining dot wrappers. `Rational.agreement` covers exceptional behavior and all widths. Full build and audit of 25,023 declarations passed. BitComplexity replayed 81 modules and the remaining RealRAM stack replayed 22.

- 12c, removed the final 21 obsolete sources, including the banked interpreter, rules, flat stack compiler and both library roots. The assembly interface now uses Frontier programs, finite registers and actual execution including halt. The old stack-balance lemmas and 3T+1 transfer compared two retired semantics. `RAMLib.Bounds` preserves the numerical recurrence and polynomial width results and connects the latter to `logWidth`. Soft bounds can use the actual polylog factor in the uniform Frontier theorem. `Prepared` and callable factor and operator proofs recover repeated queries. `Footprint.replay_program` covers read dependence. The abstract service, linear-solve and top-vector problem declarations had no implementation of their own. Actual solvers and spectral guarantees are tracked above. Regression cases about the retired syntax end with it. `Audit.lean` now rejects any retired import and checks the library graph. Build and audit of 23,187 declarations passed. RAMLib and MatrixAlgorithms replayed 49 and 142 modules.
- 12d, simplified the seven entry points using transitive reachability, preserving RAMLib's public imports. The [tutorial](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/RAMLib/README.md) follows `Regression.opposite_work` from one raw field cell to a uniform function theorem with an explicit four-instruction bound. `lake env lean -DwarningAsError=true AlgorithmTests/Foundations/Regression.lean` passed. Build, audit of 23,193 declarations and RAMLib replay (49 modules) passed.
- 12d, isolated `NonuniformCut.Graph` and `Discrepancy.Trajectory` from the corresponding execution proofs in `GraphRAM` and `TrialTest`. Removed a redundant concentration alias. The audit now checks fifteen mathematical entry points for transitive imports of machine code. A negative test marking `Discrepancy.RoundWork` as mathematical failed as intended through `RoundLevels`. The actual full build and warning-as-error audit passed for 23,193 declarations.

- 12d, closed the ledger against `git ls-tree` at `49da1e9`. All 449 original modules appear exactly once, including all 246 transitive machine clients. The [comparison](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/COMPARISON.md) covers the final source tree at `c2eaf4f`. The [build and audit](https://github.com/maxov/lean-matrix-algs/blob/4409e45e2195b0afd468d183dabf687f663388e4/README.md#build-and-audit) passed with 9,197 jobs and 23,193 declarations. All seven kernel replays passed, covering 49, 142, 298, 81, 285, 398 and 231 modules respectively in the documented order. All six Lean snippets in the guides passed with warnings treated as errors.

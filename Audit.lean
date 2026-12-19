import RealRAM
import Discrepancy
import UniformCut
import NonuniformCut
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#print axioms RealRAM.Reusable.repeated
#print axioms RealRAM.Operator.twoQueries
#print axioms RealRAM.Operator.reusable
#print axioms RealRAM.Operator.compose
#print axioms RealRAM.Operator.bilinear
#print axioms RealRAM.Operator.reciprocal_spec
#print axioms RealRAM.Shared.both
#print axioms RealRAM.Shared.emitted
#print axioms RealRAM.Shared.sameBudget
#print axioms RealRAM.Plan.computable
#print axioms RealRAM.Realization.iterateWithin
#print axioms RealRAM.Body.correct
#print axioms RealRAM.Body.foldLeft
#print axioms RealRAM.Body.zipWith
#print axioms RealRAM.Indexed.scatterAdd
#print axioms RealRAM.Indexed.gather
#print axioms RealRAM.Clients.addTwice_time
#print axioms RealRAM.Clients.solver_time
#print axioms RealRAM.Clients.sameProgram
#print axioms RealRAM.Clients.dense_bound
#print axioms RealRAM.Clients.sparse_bound
#print axioms RealRAM.Richardson.convergence
#print axioms RealRAM.Richardson.approximation
#print axioms RealRAM.Richardson.diagonalHalf
#print axioms RealRAM.Richardson.emitted
#print axioms RealRAM.Random.Tree.padded
#print axioms RealRAM.Random.RandomCode.prefix_eq
#print axioms RealRAM.Random.RandomCode.seq_eq
#print axioms RealRAM.Random.Tree.amplify
#print axioms RealRAM.Random.joint
#print axioms RealRAM.Random.Sample.prepared
#print axioms RealRAM.Random.Sample.algorithm
#print axioms RealRAM.Random.Sample.paths
#print axioms RealRAM.Random.Sample.failure_bound
#print axioms RealRAM.Random.Sample.conditional
#print axioms RealRAM.Random.Sample.expectedBits
#print axioms RealRAM.Random.Sample.expectedTime
#print axioms RealRAM.Random.Tree.no_third
#print axioms RealRAM.PhaseTwo.three
#print axioms RealRAM.Rational.agreement
#print axioms RealRAM.Rational.Fraction.value_div
#print axioms RealRAM.Rational.Fraction.below_spec
#print axioms RealRAM.Rational.Fraction.Fits.add_bound
#print axioms RealRAM.Rational.Fraction.growth_bits
#print axioms RealRAM.IntegerDot.partialSum
#print axioms RealRAM.IntegerDot.injective
#print axioms RealRAM.Freivalds.measured
#print axioms RealRAM.Freivalds.sound
#print axioms RealRAM.Freivalds.one_sided
#print axioms RealRAM.Flat.simulation
#print axioms RealRAM.Flat.linear
#print axioms RealRAM.Flat.registerBound
#print axioms RealRAM.Flat.vector
#print axioms RealRAM.Flat.dense_flat
#print axioms RealRAM.Flat.sparse_flat
#print axioms RealRAM.Flat.everyTape
#print axioms RealRAM.Flat.sampler_failure
#print axioms RealRAM.Bit.multiply
#print axioms RealRAM.Bit.streaming
#print axioms RealRAM.Bit.paired
#print axioms RealRAM.Bit.mixed
#print axioms RealRAM.Bit.tapeDot
#print axioms RealRAM.Bit.locality
#print axioms RealRAM.Bit.simulate
#print axioms RealRAM.Schedule.measured_eq
#print axioms RealRAM.Richardson.counts
#print axioms RealRAM.Richardson.placementIndependent
#print axioms RealRAM.Shared.once
#print axioms RealRAM.Random.Tree.conditional_union
#print axioms RealRAM.Random.Tree.leaf_mass
#print axioms RealRAM.Flat.sampler_finite
#print axioms RealRAM.Freivalds.time
#print axioms RealRAM.Freivalds.zeroTrials
#print axioms RealRAM.Code.reads_sound
#print axioms RealRAM.PhaseTwo.solverAnswer
#print axioms RealRAM.Bit.sameDot
#print axioms RealRAM.Bit.rational_dot
#print axioms RealRAM.Wire.scan
#print axioms RealRAM.Wire.rewind
#print axioms RealRAM.Wire.simulate
#print axioms RealRAM.Wire.bound
#print axioms RealRAM.Wire.Proc.fetch
#print axioms RealRAM.Wire.Q.inv_val
#print axioms RealRAM.Wire.Q.below
#print axioms RealRAM.Wire.Q.equal
#print axioms RealRAM.Wire.decodeN
#print axioms RealRAM.Wire.decodeQ
#print axioms RealRAM.Wire.number_eq
#print axioms RealRAM.Wire.real_eq
#print axioms RealRAM.Wire.guard_eq
#print axioms RealRAM.Wire.correct
#print axioms RealRAM.Wire.execute_steps
#print axioms RealRAM.Wire.growth
#print axioms RealRAM.Wire.certify
#print axioms RealRAM.Wire.transfer
#print axioms RealRAM.Wire.priced
#print axioms RealRAM.Wire.compiledDot
#print axioms RealRAM.Wire.twoMachines
#print axioms RealRAM.Wire.fractionRun
#print axioms RealRAM.Wire.empty
#print axioms RealRAM.Wire.cancel
#print axioms RealRAM.Richardson.solverPeak
#print axioms RealRAM.Richardson.denseFlat
#print axioms RealRAM.Richardson.sparseFlat
#print axioms RealRAM.zeroSteps
#print axioms RealRAM.NatExpr.le_peak
#print axioms RealRAM.Code.frame
#print axioms RealRAM.Triple.loop
#print axioms RealRAM.Triple.loop_peak
#print axioms RealRAM.Triple.withPeak
#print axioms RealRAM.Algorithm.comp
#print axioms RealRAM.Algorithm.relComp
#print axioms RealRAM.Algorithm.view
#print axioms RealRAM.Algorithm.iterate
#print axioms RealRAM.VectorAdd.exactRun
#print axioms RealRAM.VectorAdd.computable
#print axioms RealRAM.VectorAdd.linear
#print axioms RealRAM.VectorAdd.undercharge
#print axioms RealRAM.VectorAdd.noFreeAddition
#print axioms RealRAM.VectorAdd.twiceComputable
#print axioms RealRAM.VectorAdd.preserves
#print axioms RealRAM.Dot.algorithm
#print axioms RealRAM.Bilinear.computable
#print axioms RealRAM.Bilinear.preserves
#print axioms RealRAM.Bilinear.dense_linear
#print axioms RealRAM.Bilinear.sparse_linear
#print axioms RealRAM.Regression.wrongBank
#print axioms RealRAM.Regression.clobber
#print axioms RealRAM.Regression.duplicateResult
#print axioms RealRAM.ComputableWithin.comp
#print axioms RealRAM.Hoare.times
#print axioms RealRAM.Hoare.amortized_loop
#print axioms RealRAM.Hoare.early
#print axioms RealRAM.divide_bound
#print axioms RealRAM.PairInput.add_linear
#print axioms RealRAM.PairInput.dot_linear
#print axioms RealRAM.PairInput.dot_not_free
#print axioms RealRAM.PairInput.squared_sum
#print axioms RealRAM.Dense.mul_spec
#print axioms RealRAM.COO.mul_spec
#print axioms RealRAM.Graph.energy_eq
#print axioms RealRAM.Graph.quadratic_spec
#print axioms RealRAM.SystemInput.lap_linear
#print axioms RealRAM.Solver.contract_step
#print axioms RealRAM.Solver.refinement
#print axioms RealRAM.Solver.runtime
#print axioms RealRAM.SystemInput.solve_time
#print axioms RealRAM.Service.first
#print axioms RealRAM.SystemInput.iterations_O
#print axioms RealRAM.maximum_spec
#print axioms RealRAM.minimum_spec
#print axioms RealRAM.Graph.flowEnergy_spec
#print axioms RealRAM.Dense.pivot
#print axioms RealRAM.Dense.stage_spec
#print axioms RealRAM.Dense.gaussJordan_eq
#print axioms RealRAM.Dense.solve_cast
#print axioms RealRAM.Dense.nonsingular_iff
#print axioms RealRAM.Dense.checkedInverse_spec
#print axioms RealRAM.Dense.gramCheck_spec
#print axioms RealRAM.Dense.inverse_cubic
#print axioms RealRAM.Dense.solve_spec
#print axioms RealRAM.Dense.solve_cubic
#print axioms RealRAM.Graph.simple_spec
#print axioms RealRAM.COO.transpose_copy
#print axioms RealRAM.ComputableWithin.iterate
#print axioms RealRAM.energy_of_sum
#print axioms RealRAM.ComputableWithin.branch
#print axioms RealRAM.ComputableInO.soft

-- Phase 1 of the graph optimization tests.
#print axioms RealRAM.Cut.energy_eq_capacity
#print axioms RealRAM.Cut.evaluate_keep
#print axioms RealRAM.Cut.score_linear
#print axioms RealRAM.Smoothing.minimizer_iff
#print axioms RealRAM.Smoothing.unique_minimizer
#print axioms RealRAM.Smoothing.minimum_value
#print axioms RealRAM.Smoothing.cut_minimum
#print axioms RealRAM.Smoothing.contraction
#print axioms RealRAM.Smoothing.converges
#print axioms RealRAM.Smoothing.program_error
#print axioms RealRAM.Smoothing.linear
#print axioms RealRAM.Hoare.countdown
#print axioms RealRAM.Tournament.repair_spec
#print axioms RealRAM.Tournament.sort_spec
#print axioms RealRAM.Tournament.sort_bound
#print axioms RealRAM.Sweep.scan_signed_spec
#print axioms RealRAM.Sweep.scan_linear
#print axioms RealRAM.Sweep.program_spec
#print axioms RealRAM.Sweep.solvable
#print axioms RealRAM.Sweep.growth
#print axioms RealRAM.Sweep.scored_spec
#print axioms RealRAM.Sweep.scored_bound
#print axioms RealRAM.Electrical.solve
#print axioms RealRAM.Electrical.symmetric
#print axioms RealRAM.Electrical.row_sum
#print axioms RealRAM.Electrical.nonneg
#print axioms RealRAM.Electrical.outflow_eq
#print axioms RealRAM.Electrical.escape
#print axioms RealRAM.Electrical.fast_outflow
#print axioms RealRAM.Electrical.load_formula
#print axioms RealRAM.Electrical.eventual_stop
#print axioms RealRAM.Electrical.endpoint_law
#print axioms RealRAM.Electrical.Measured.escape_limit
#print axioms RealRAM.Electrical.program_spec
#print axioms RealRAM.Electrical.solver_bound
#print axioms RealRAM.Electrical.dense_spec
#print axioms RealRAM.Electrical.dense_bound
#print axioms RealRAM.Electrical.path_dense
#print axioms RealRAM.Electrical.path_load_mean
#print axioms RealRAM.PhaseOneChecks.path_evaluator
#print axioms RealRAM.PhaseOneChecks.path_sweep_ram
#print axioms RealRAM.PhaseOneChecks.path_scored
#print axioms RealRAM.PhaseOneChecks.one_step_ram
#print axioms RealRAM.PhaseOneChecks.overlap

#print axioms MatrixDiscrepancy.signing
#print axioms MatrixDiscrepancy.signing_operatorNorm
#print axioms MatrixDiscrepancy.normalized_trial
#print axioms MatrixDiscrepancy.Binomial.grid_signing
#print axioms MatrixDiscrepancy.Binomial.bcap_rational
#print axioms MatrixDiscrepancy.RationalProjector.rational_cost_column
#print axioms MatrixDiscrepancy.disk_model_of_perturbations
#print axioms MatrixDiscrepancy.StepCount.analytic_terminates
#print axioms MatrixDiscrepancy.Algorithm.certified
#print axioms MatrixDiscrepancy.Algorithm.Input.round_correct
#print axioms MatrixDiscrepancy.Algorithm.Input.directions
#print axioms MatrixDiscrepancy.Algorithm.Input.trial_test
#print axioms MatrixDiscrepancy.RationalProjector.RowSelect.select_spec
#print axioms MatrixDiscrepancy.RationalProjector.RowSelect.cost_bound
#print axioms MatrixDiscrepancy.Algorithm.Input.directions_unique
#print axioms MatrixDiscrepancy.Algorithm.State.firstNear_min
#print axioms MatrixDiscrepancy.Algorithm.State.dropEnum_strictMono
#print axioms MatrixDiscrepancy.RationalProjector.RowSelect.projection_eq
#print axioms MatrixDiscrepancy.RationalProjector.RowSelect.scanColumns_spec
#print axioms MatrixDiscrepancy.RationalProjector.RowSelect.test_spec
#print axioms MatrixDiscrepancy.Gaussian.Exact.coeffRun_correct
#print axioms MatrixDiscrepancy.Gaussian.Exact.interpolate_spec
#print axioms MatrixDiscrepancy.Gaussian.Exact.search_correct
#print axioms MatrixDiscrepancy.Gaussian.Exact.inverse_correct

#print axioms UniformCut.RAM.reference
#print axioms UniformCut.Work.reference_measured
#print axioms UniformCut.Work.fast
#print axioms UniformCut.Work.measured
#print axioms UniformCut.Work.capped
#print axioms UniformCut.Valid.load_formula
#print axioms UniformCut.RAM.scoreList_spec
#print axioms UniformCut.RAM.scan_halves
#print axioms UniformCut.RAM.sweep_halves
#print axioms UniformCut.RAM.dense_solve_spec
#print axioms UniformCut.RAM.solve_spec
#print axioms UniformCut.SparseTests.scatterRAM_spec
#print axioms UniformCut.SparseTests.scatterRAM_time

#print axioms SC.integrality_gap
#print axioms SC.nonuniform_sparsest_cut
#print axioms SC.randomized_rounding
#print axioms SC.plan_amplified
#print axioms SC.euclidean_embedding
#print axioms SC.real_distances_iff
#print axioms SC.rational_rounding
#print axioms SC.ball_grid_compress
#print axioms SC.sdp_as_matrices
#print axioms SC.rational_perturb
#print axioms SC.rational_infimum
#print axioms SC.zero_or_lower
#print axioms SC.fastScore_size
#print axioms SC.fastScore_cast
#print axioms SC.rationalSweep_wins
#print axioms SC.algorithm_success
#print axioms SC.repeat_success
#print axioms SC.factor_correct
#print axioms SC.gram_rounding
#print axioms SC.factor_polynomial
#print axioms SC.polynomial_randomness
#print axioms SC.tape_success
#print axioms SC.high_probability
#print axioms SC.solver_point_exists
#print axioms SC.freeCut_some
#print axioms SC.freeCut_none
#print axioms SC.rounding_reduction
#print axioms SC.rational_guarantee
#print axioms SC.hamming_valid
#print axioms SC.hamming_energy
#print axioms SC.cube_sharpness
#print axioms SC.cube_attains
#print axioms SC.hamming_cuts
#print axioms SC.hamming_rounding
#print axioms SC.graph_cut_spec
#print axioms SC.graph_integrality_gap
#print axioms SC.tapeLength_le

-- Make the audit fail the build check if any library declaration
-- depends on an axiom outside the standard Lean foundation.
open Lean in
run_cmd do
  let env ← getEnv
  -- Check source coverage as well as axioms. Module data also includes
  -- private declarations and the bridge lemmas in the RealRAM namespace.
  let mut names : Array Name := #[]
  for root in [`RealRAM, `Discrepancy, `UniformCut, `NonuniformCut] do
    let some rootIdx := env.getModuleIdx? root | throwError "Missing library {root}"
    names := names ++ env.header.moduleData[rootIdx]!.constNames
    let mut modules := 0
    let before := names.size
    for file in ← System.FilePath.readDir root.toString do
      if file.path.extension == some "lean" then
        let some stem := file.path.fileStem | throwError "Missing module name"
        let mod := Name.str root stem
        let some idx := env.getModuleIdx? mod | throwError "Unimported source module {mod}"
        let some data := env.header.moduleData[idx]? | throwError "Missing module data for {mod}"
        names := names ++ data.constNames
        modules := modules + 1
    if names.size == before then throwError "No {root} declarations found"
    logInfo m!"Included {modules} {root} modules."
  let collectAll : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := (collectAll.run env).run {}
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {names.size} declarations across the project. All dependencies passed."

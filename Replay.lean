import Lean
import Lean.Replay

/-!
Recheck a library and its local dependencies in a fresh environment containing
only external imports. Use `lake env lean --run Replay.lean UniformCut` or
omit the argument to check `Discrepancy`.
-/
open Lean

private def discrepancyTargets := #[`MatrixDiscrepancy.signing_operatorNorm,
    `MatrixDiscrepancy.Algorithm.Input.round_correct,
    `MatrixDiscrepancy.Algorithm.Input.directions_unique,
    `MatrixDiscrepancy.Algorithm.Input.trial_test,
    `MatrixDiscrepancy.RationalProjector.RowSelect.test_spec,
    `MatrixDiscrepancy.Gaussian.Exact.interpolate_spec,
    `RealRAM.Dense.gaussJordan_eq]

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (root, targets) ← match args with
    | [] | ["Discrepancy"] => pure (`Discrepancy, discrepancyTargets)
    | ["RealRAM"] => pure (`RealRAM, #[`RealRAM.VectorAdd.exactRun,
        `RealRAM.Clients.dense_bound, `RealRAM.Clients.sparse_bound,
        `RealRAM.Random.Sample.algorithm, `RealRAM.Rational.agreement,
        `RealRAM.Freivalds.sound, `RealRAM.Flat.linear, `RealRAM.Flat.sampler_failure,
        `RealRAM.Bit.paired, `RealRAM.Bit.sameDot, `RealRAM.Wire.priced,
        `RealRAM.Wire.twoMachines, `RealRAM.Wire.fractionRun, `RealRAM.Code.reads_sound,
        `RealRAM.Richardson.denseFlat, `RealRAM.Richardson.sparseFlat,
        `RealRAM.Richardson.counts, `RealRAM.Flat.sampler_finite,
        `RealRAM.VectorAdd.noFreeAddition, `RealRAM.VectorAdd.twiceComputable,
        `RealRAM.Bilinear.dense_linear, `RealRAM.Bilinear.sparse_linear,
        `RealRAM.Elim.RAM.measured_batch, `RealRAM.Elim.Pool.law,
        `RealRAM.Quantile.law, `RealRAM.Elim.Checks.two_edges,
        `RealRAM.Elim.expected_charge, `RealRAM.Elim.cap,
        `RealRAM.Elim.Incidence.builder_spec, `RealRAM.Elim.Incidence.within,
        `RealRAM.Elim.Incidence.trial_law,
        `RealRAM.Elim.Incidence.measured_steps, `RealRAM.Elim.Incidence.measured_cap,
        `RealRAM.Elim.Incidence.Checks.stale, `RealRAM.Elim.Incidence.Checks.empty,
        `RealRAM.Elim.Incidence.Checks.three_vertices,
        `RealRAM.Code.untouched, `RealRAM.Elim.Light.join, `RealRAM.Elim.Bounded.update,
        `RealRAM.Elim.coordinates, `RealRAM.Elim.Moment.variance,
        `RealRAM.Elim.pivot_variance, `RealRAM.Elim.next_reserve,
        `RealRAM.Elim.action_variance, `RealRAM.Elim.Incidence.directional_trial,
        `RealRAM.Elim.MGF.local_bound, `RealRAM.Elim.MGF.edge_mgf,
        `RealRAM.Elim.MGF.batch_mgf, `RealRAM.Elim.MGF.corrected,
        `RealRAM.Elim.MGF.uniform_mgf, `RealRAM.Elim.MGF.barrier_step,
        `RealRAM.Elim.MGF.stopped, `RealRAM.Elim.MGF.spectral_tail,
        `RealRAM.Elim.log_spectral, `RealRAM.Elim.Incidence.log_builder,
        `RealRAM.Elim.draws_mgf, `RealRAM.Elim.draws_tail,
        `RealRAM.SparseFactor.raw_query,
        `RealRAM.Elim.total_variance, `RealRAM.Elim.spectral_failure,
        `RealRAM.Elim.Incidence.spectral_trial, `RealRAM.Elim.Incidence.builder_failure])
    | ["UniformCut"] => pure (`UniformCut, #[`UniformCut.RAM.reference,
        `UniformCut.Work.measured, `UniformCut.RAM.solve_spec, `UniformCut.RAM.sweep_halves,
        `UniformCut.SparseTests.scatterRAM_time, `UniformCut.Checks.path_list,
        `UniformCut.RAM.sparse_precision, `UniformCut.RAM.build_and_query,
        `UniformCut.RAM.dominant_solve, `UniformCut.SparseChecks.supplied_chain,
        `RealRAM.Schur.graph_after_pivot, `RealRAM.Schur.congruence,
        `RealRAM.Schur.sampled_schur, `RealRAM.Schur.RAM.compile_spec,
        `RealRAM.Schur.Trace.preconditioner, `RealRAM.Schur.grounded_preconditioner,
        `RealRAM.Elim.from_tapes, `RealRAM.Elim.Valid.ram_step,
        `RealRAM.Elim.Path.factor, `UniformCut.RAM.sampled_query,
        `UniformCut.RAM.sampled_solve, `UniformCut.SampledChecks.singleton,
        `UniformCut.RAM.solve_failure, `UniformCut.RAM.sampled_trial,
        `UniformCut.RAM.check_spec, `UniformCut.RAM.checkInput_exists,
        `UniformCut.RAM.verdict, `UniformCut.RAM.checked_trial,
        `UniformCut.RAM.accepted_error, `UniformCut.RAM.checkTime_eq,
        `UniformCut.RAM.expected_checked, `UniformCut.RAM.checked_within,
        `UniformCut.TrialChecks.chain_cost, `UniformCut.TrialChecks.chain_trial,
        `UniformCut.RAM.near_trial, `UniformCut.RAM.checked_near_trial,
        `UniformCut.RAM.rate_trial, `UniformCut.RAM.walk_trial,
        `UniformCut.RAM.checkedLimit_le, `UniformCut.RAM.near_bigO,
        `UniformCut.RAM.expected_near, `UniformCut.TrialChecks.chain_log_trial,
        `UniformCut.TrialChecks.chain_limits, `UniformCut.TrialChecks.large_split,
        `UniformCut.TrialChecks.empty_limits,
        `UniformCut.RAM.Exact.sdd_solve, `UniformCut.RAM.Exact.lap_solve,
        `UniformCut.ExactChecks.split_chain, `UniformCut.ExactChecks.singular])
    | _ => throw <| IO.userError "Usage: lake env lean --run Replay.lean [RealRAM|Discrepancy|UniformCut]"
  let source ← importModules #[{ module := root }] {}
  let mut deps : Array Import := #[]
  let mut count := 0
  let isProj (n : Name) := root.isPrefixOf n || (`RealRAM).isPrefixOf n
  for n in source.header.moduleNames, md in source.header.moduleData do
    if isProj n then
      count := count + 1
      for i in md.imports do
        if !(isProj i.module) && !deps.any (fun d => d.module == i.module) then
          deps := deps.push i
      for c in md.constants do
        if let .axiomInfo _ := c then
          throw <| IO.userError s!"Unexpected project axiom {c.name}"
        if c.getUsedConstantsAsSet.contains `sorryAx then
          throw <| IO.userError s!"Placeholder in {c.name}"
  let env ← importModules deps {}
  for name in targets do
    if env.contains name then throw <| IO.userError s!"Already imported {name}"
  -- Keep each module's private helper names local to its elaboration environment.
  -- Reuse the checked kernel declarations when replaying its dependents.
  let mut result := env
  for n in source.header.moduleNames, md in source.header.moduleData do
    if isProj n then
      let mut cs : Std.HashMap Name ConstantInfo := {}
      for c in md.constants do
        if (result.toKernelEnv.find? c.name).isNone then cs := cs.insert c.name c
      let next ← Lean.Environment.replay cs result
      result := Lean.Environment.ofKernelEnv next.toKernelEnv
  for name in targets do
    unless (result.toKernelEnv.find? name).isSome do throw <| IO.userError s!"Missing after replay: {name}"
  IO.println s!"Kernel replay succeeded for {count} modules."

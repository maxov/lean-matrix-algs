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
        `RealRAM.Bilinear.dense_linear, `RealRAM.Bilinear.sparse_linear])
    | ["UniformCut"] => pure (`UniformCut, #[`UniformCut.RAM.reference,
        `UniformCut.Work.measured, `UniformCut.RAM.solve_spec, `UniformCut.RAM.sweep_halves,
        `UniformCut.SparseTests.scatterRAM_time, `UniformCut.Checks.path_list])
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

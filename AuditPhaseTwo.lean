import RealRAM.PhaseTwo
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit the complete local import closure of the Phase 2 client and
examples independently of any unrelated work in the checkout. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  let mut mods := 0
  for n in env.header.moduleNames, data in env.header.moduleData do
    if (`RealRAM).isPrefixOf n then
      names := names ++ data.constNames
      mods := mods + 1
  unless mods > 0 do throwError "No RealRAM modules"
  let check : CollectAxioms.M Unit := names.forM CollectAxioms.collect
  let (_, state) := (check.run env).run {}
  for ax in state.axioms do
    unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
      throwError "Unexpected axiom {ax}"
  logInfo m!"Audited {names.size} declarations in {mods} RealRAM modules."

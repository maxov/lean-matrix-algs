import Lean
import Lean.Replay

/-!
Recheck a library, its regression suite and its local dependencies in a fresh environment containing
only external imports. Use `lake env lean --run Replay.lean UniformCut` or
omit the argument to check `Discrepancy`.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := (args.headD "Discrepancy").toName
  let libraries := #[`RAMLib, `MatrixAlgorithms, `GraphAlgorithms, `Discrepancy, `BitComplexity,
    `UniformCut, `NonuniformCut]
  unless args.length ≤ 1 && libraries.contains root do
    throw <| IO.userError "Expected one project library name"
  let source ← importModules #[{ module := root }, { module := root ++ `Tests }] {}
  let mut deps : Array Import := #[]
  let mut count := 0
  let isProj (n : Name) := libraries.any (·.isPrefixOf n)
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
  let mut result := env.toKernelEnv
  for n in source.header.moduleNames, md in source.header.moduleData do
    if isProj n then
      let mut cs : Std.HashMap Name ConstantInfo := {}
      for c in md.constants do
        if (result.find? c.name).isNone then cs := cs.insert c.name c
      result ← Lean.Kernel.Environment.replay cs result
      for c in md.constants do
        -- Kernel replay omits compiler-generated unsafe and partial implementations.
        unless c.isUnsafe || c.isPartial || (result.find? c.name).isSome do
          throw <| IO.userError s!"Missing after replay: {c.name}"
  if count == 0 then throw <| IO.userError "No project modules"
  IO.println s!"Kernel replay succeeded for {count} modules."

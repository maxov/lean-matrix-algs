import Lean
import Lean.Replay

/-!
Recheck a library and its local dependencies in a fresh environment with
only external imports. Invoke with a Lake target, e.g.
`lake env lean --run Replay.lean Solvers`. Use `Tests` for regression clients or
`Compatibility` for all old entry points. With no argument replay the entire project once.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let roots := #[`Foundations, `Computation, `Algorithms.Streams,
    `Algorithms.Structures, `Algorithms.Numerics, `Algorithms.Matrix,
    `Algorithms.Solvers, `Algorithms.Graph, `Algorithms.Laplacian,
    `Algorithms.Cut.Common, `Applications.Discrepancy, `Applications.Cut,
    `Theory, `Tests, `Examples]
  let compat := #[`AlgorithmMath, `RAMLib, `MatrixKernels, `LinearSolvers,
    `GraphAlgorithms, `BitComplexity, `Discrepancy, `SparsestCut,
    `MatrixAlgorithms, `UniformCut, `NonuniformCut, `AlgorithmTests]
  let targets := #[`Foundations, `Computation, `Streams,
    `Structures, `Numerics, `Matrix,
    `Solvers, `Graph, `Laplacian,
    `Common, `Discrepancy, `Cut,
    `Theory, `Tests, `Examples]
  let target := args.headD "all"
  let imports := if target == "all" then roots ++ compat
    else if target == "Compatibility" then compat
    else (targets.zip roots).filterMap fun (name, root) =>
      if name == target.toName || root == target.toName then some root else none
  unless args.length ≤ 1 && !imports.isEmpty do
    throw <| IO.userError "Expected a project library name"
  let source ← importModules (imports.map fun n => { module := n }) {}
  let mut deps : Array Import := #[]
  let mut count := 0
  let isProj (n : Name) := roots.any (·.isPrefixOf n) || compat.contains n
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
  IO.println s!"{target} kernel replay succeeded for {count} modules."

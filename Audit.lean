import RAMLib
import MatrixAlgorithms
import GraphAlgorithms
import RealRAM
import Discrepancy
import UniformCut
import NonuniformCut
import Lean.Util.CollectAxioms
import Lean.Elab.Command

-- Make the audit fail the build check if any library declaration
-- depends on an axiom outside the standard Lean foundation.
open Lean in
run_cmd do
  let env ← getEnv
  -- The public Frontier libraries must stay usable without the banked interpreter.
  -- Check every direct local import so this also holds for transitive dependencies.
  let roots := #[`RAMLib, `MatrixAlgorithms, `GraphAlgorithms, `RealRAM, `Discrepancy,
    `UniformCut, `NonuniformCut]
  let banked (m : Name) := (`MatrixAlgorithms.Banked).isPrefixOf m ||
    (`GraphAlgorithms.Banked).isPrefixOf m
  let layer (m : Name) :=
    if (`RAMLib).isPrefixOf m then 0
    else if (`MatrixAlgorithms).isPrefixOf m && !banked m then 1
    else if (`GraphAlgorithms).isPrefixOf m && !banked m then 2
    else 3
  -- Imports precede their clients in the environment. Track indirect paths
  -- through the shared UniformCut mathematics as well as direct machine imports.
  let mut legacy : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if banked mod || (`RealRAM).isPrefixOf mod || data.imports.any (legacy.contains ·.module) then
      legacy := legacy.insert mod
      if (`NonuniformCut).isPrefixOf mod || (`Discrepancy).isPrefixOf mod ||
          #[`UniformCut.Electrical, `UniformCut.DenseSolve, `UniformCut.Reference, `UniformCut.Complete,
            `UniformCut.SparseScatter, `UniformCut.SweepRAM, `UniformCut.Checks,
            `UniformCut.SparseChecks, `UniformCut.SparseSolve,
            `UniformCut.Chain, `UniformCut.ExactChecks, `UniformCut.ExactElimination].contains mod then
        throwError "Banked dependency in {mod}"
    if layer mod < 3 then
      for i in data.imports do
        if roots.any (·.isPrefixOf i.module) && layer i.module > layer mod then
          throwError "Unexpected dependency from {mod} to {i.module}"
  -- Check source coverage as well as axioms. Module data also includes
  -- private declarations and the bridge lemmas in the RealRAM namespace.
  let mut names : Array Name := #[]
  for root in roots do
    let some rootIdx := env.getModuleIdx? root | throwError "Missing library {root}"
    names := names ++ env.header.moduleData[rootIdx]!.constNames
    let mut modules : Nat := 0
    let before := names.size
    for file in ← System.FilePath.walkDir root.toString do
      if file.extension == some "lean" then
        let mod := (file.withExtension "").components.foldl Name.str .anonymous
        let some idx := env.getModuleIdx? mod | throwError "Unimported source module {mod}"
        let some data := env.header.moduleData[idx]? | throwError "Missing module data for {mod}"
        names := names ++ data.constNames
        modules := modules + 1
    if names.size == before then throwError "No {root} declarations found"
    logInfo m!"Included {modules} {root} modules."
  for name in names do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"Audited {names.size} declarations across the project. All dependencies passed."

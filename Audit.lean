import RAMLib
import MatrixAlgorithms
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
  -- Check source coverage as well as axioms. Module data also includes
  -- private declarations and the bridge lemmas in the RealRAM namespace.
  let mut names : Array Name := #[]
  for root in [`RAMLib, `MatrixAlgorithms, `RealRAM, `Discrepancy, `UniformCut, `NonuniformCut] do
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

import RAMLib
import RAMLib.Tests
import MatrixAlgorithms
import MatrixAlgorithms.Tests
import GraphAlgorithms
import GraphAlgorithms.Tests
import BitComplexity
import BitComplexity.Tests
import Discrepancy
import Discrepancy.Tests
import UniformCut
import UniformCut.Tests
import NonuniformCut
import NonuniformCut.Tests
import Lean.Util.CollectAxioms
import Lean.Elab.Command

-- Make the audit fail the build check if any library declaration
-- depends on an axiom outside the standard Lean foundation.
open Lean in
run_cmd do
  let env ← getEnv
  -- Check the import boundary at every local module, including private imports.
  let roots := #[`RAMLib, `MatrixAlgorithms, `GraphAlgorithms, `BitComplexity, `Discrepancy,
    `UniformCut, `NonuniformCut]
  let uses (src dst : Name) :=
    src == dst || dst == `RAMLib ||
    (src != `RAMLib && dst == `MatrixAlgorithms) ||
    (#[`UniformCut, `NonuniformCut].contains src && dst == `GraphAlgorithms) ||
    (src == `NonuniformCut && dst == `UniformCut)
  -- The import header lists dependencies before clients. Mark each local
  -- module that reaches a machine, including through another library.
  let math := #[`MatrixAlgorithms.BoxQuadratic, `MatrixAlgorithms.PairSums, `MatrixAlgorithms.Normal,
    `MatrixAlgorithms.GaussJordan, `MatrixAlgorithms.SparseFactor,
    `MatrixAlgorithms.Convergence, `GraphAlgorithms.ElectricalWalk, `GraphAlgorithms.Smoothing,
    `GraphAlgorithms.ExactFactor, `GraphAlgorithms.IncidenceLaw, `GraphAlgorithms.StoppedElimination,
    `RAMLib.TailRec, `UniformCut.Improve, `UniformCut.LocalMinimum, `UniformCut.Complete, `UniformCut.Capped, `NonuniformCut.Graph, `NonuniformCut.EndToEnd,
    `Discrepancy.Existence, `Discrepancy.Charpoly, `Discrepancy.Unique]
  let mut machine : Std.HashSet Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if #[`RealRAM, `MatrixAlgorithms.Banked, `GraphAlgorithms.Banked, `NonuniformCut.Banked].any
        (·.isPrefixOf mod) then
      throwError "Retired machine dependency {mod}"
    if roots.contains mod.getRoot then
      for i in data.imports do
        if roots.contains i.module.getRoot && !uses mod.getRoot i.module.getRoot then
          throwError "Unexpected dependency from {mod} to {i.module}"
        if machine.contains i.module || (i.module.getRoot == `RAMLib && i.module != `RAMLib.TailRec) ||
            #[`CslibFrontier.Computability, `Cslib.Computability].any (·.isPrefixOf i.module) then
          if math.contains mod then
            throwError "Mathematical module {mod} imports machine code via {i.module}"
          machine := machine.insert mod
  -- Include private declarations and require every library source to be imported.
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

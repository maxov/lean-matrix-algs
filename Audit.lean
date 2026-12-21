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
  let math := #[`MatrixAlgorithms.Types, `MatrixAlgorithms.Vector.Basic, `MatrixAlgorithms.Dense.Basic,
    `MatrixAlgorithms.COO.Basic, `MatrixAlgorithms.Sparse, `MatrixAlgorithms.Flat, `MatrixAlgorithms.Median,
    `MatrixAlgorithms.Freivalds, `RAMLib.Rejection, `BitComplexity.Fraction, `BitComplexity.IntegerDot,
    `GraphAlgorithms.Basic, `GraphAlgorithms.Cut, `GraphAlgorithms.Energy.Basic,
    `MatrixAlgorithms.BoxQuadratic, `MatrixAlgorithms.PairSums, `MatrixAlgorithms.Normal,
    `MatrixAlgorithms.GaussJordan, `MatrixAlgorithms.Elimination.Basic, `MatrixAlgorithms.Rank,
    `MatrixAlgorithms.SparseFactor,
    `MatrixAlgorithms.Convergence, `GraphAlgorithms.ElectricalWalk, `GraphAlgorithms.Smoothing,
    `GraphAlgorithms.ExactFactor, `GraphAlgorithms.IncidenceLaw, `GraphAlgorithms.StoppedElimination,
    `RAMLib.TailRec, `UniformCut.Improve, `UniformCut.LocalMinimum, `UniformCut.Complete,
    `UniformCut.Capped, `NonuniformCut.Graph, `NonuniformCut.EndToEnd,
    `Discrepancy.Existence, `Discrepancy.Charpoly, `Discrepancy.Unique]
  let internalModules := #[`MatrixAlgorithms.OperatorStack, `MatrixAlgorithms.OperatorLink,
    `MatrixAlgorithms.OperatorInvoke, `MatrixAlgorithms.PlanStep, `MatrixAlgorithms.Solver.Loop,
    `GraphAlgorithms.Energy.Scan]
  let compat := #[`MatrixAlgorithms.DenseWork, `MatrixAlgorithms.OperatorAlgebra,
    `MatrixAlgorithms.OperatorCost, `MatrixAlgorithms.PairReduction, `MatrixAlgorithms.PairSums,
    `MatrixAlgorithms.PlanSolver, `MatrixAlgorithms.Reductions, `MatrixAlgorithms.Sparse,
    `MatrixAlgorithms.SparseWork]
  let isTest (mod : Name) :=
    (mod.getRoot ++ `Tests).isPrefixOf mod || mod.toString.endsWith "Checks" ||
    mod.toString.endsWith "Examples" ||
    #[`GraphAlgorithms.ChooseCheck, `RAMLib.Regression, `MatrixAlgorithms.Tutorial].contains mod
  let mut machine : Std.HashSet Name := {}
  let mut solver : Std.HashSet Name := {}
  let mut publicModules : Std.HashSet Name := {}
  let mut testModules : Std.HashSet Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if #[`RealRAM, `MatrixAlgorithms.Banked, `GraphAlgorithms.Banked, `NonuniformCut.Banked].any
        (·.isPrefixOf mod) then
      throwError "Retired machine dependency {mod}"
    if #[`CslibFrontier.Computability, `Cslib.Computability].any (·.isPrefixOf mod) ||
        (!roots.contains mod.getRoot && data.imports.any (fun i => machine.contains i.module)) then
      machine := machine.insert mod
    if roots.contains mod.getRoot then
      if mod == `MatrixAlgorithms.PreconditionedInput || mod == `MatrixAlgorithms.RichardsonInput then
        solver := solver.insert mod
      for i in data.imports do
        if internalModules.contains i.module &&
            (mod.getRoot != i.module.getRoot || (mod.getRoot ++ `Tests).isPrefixOf mod) then
          throwError "Use the public interface in {mod} instead of {i.module}"
        if roots.contains i.module then
          throwError "Use a focused import in {mod} instead of {i.module}"
        if !isTest mod && (isTest i.module || compat.contains i.module) then
          throwError "Production import {mod} depends on test or compatibility module {i.module}"
        if solver.contains i.module then
          solver := solver.insert mod
          if #[`MatrixAlgorithms.Operator.Family, `MatrixAlgorithms.Operator.Plans,
              `MatrixAlgorithms.Operator.Normal].contains mod then
            throwError "Operator API {mod} depends on a solver via {i.module}"
        if mod.getRoot == `GraphAlgorithms && i.module == `MatrixAlgorithms.NormalWork then
          throwError "Use MatrixAlgorithms.Operator.Normal in {mod}"
        if roots.contains i.module.getRoot && !uses mod.getRoot i.module.getRoot then
          throwError "Unexpected dependency from {mod} to {i.module}"
        if machine.contains i.module ||
            (i.module.getRoot == `RAMLib && !#[`RAMLib.TailRec, `RAMLib.Rejection].contains i.module) then
          if math.contains mod then
            throwError "Mathematical module {mod} imports machine code via {i.module}"
          machine := machine.insert mod
  -- Walk backwards so dual-root audit imports cannot mask missing public imports.
  for root in roots do
    publicModules := publicModules.insert root
    testModules := testModules.insert (root ++ `Tests)
  for mod in env.header.moduleNames.reverse do
    if !roots.contains mod.getRoot then continue
    let some idx := env.getModuleIdx? mod | throwError "Missing {mod}"
    for i in env.header.moduleData[idx]!.imports do
      if mod.getRoot != i.module.getRoot then continue
      if publicModules.contains mod then publicModules := publicModules.insert i.module
      if testModules.contains mod then testModules := testModules.insert i.module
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
        if isTest mod || compat.contains mod then
          unless testModules.contains mod && !publicModules.contains mod do
            throwError "{mod} must be reachable only from {root}.Tests"
        else unless publicModules.contains mod do
          throwError "Missing public import for {mod} in {root}"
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

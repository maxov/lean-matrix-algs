import AlgorithmMath
import RAMLib
import MatrixKernels
import LinearSolvers
import GraphAlgorithms
import BitComplexity
import Discrepancy
import SparsestCut
import AlgorithmTests
import MatrixAlgorithms
import UniformCut
import NonuniformCut
import Lean.Util.CollectAxioms
import Lean.Elab.Command

-- Read the compiled imports, including private imports. Each target must
-- expose its own sources, even if another target happens to import them.
open Lean in
run_cmd do
  let env ← getEnv
  let roots := #[`AlgorithmMath, `RAMLib, `MatrixKernels, `LinearSolvers, `GraphAlgorithms,
    `BitComplexity, `Discrepancy, `SparsestCut, `AlgorithmTests]
  let compat := #[`MatrixAlgorithms, `UniformCut, `NonuniformCut]
  -- Apply the same dependency order to mathematical subjects as to the
  -- corresponding implementations. In particular the shared matrix theory
  -- cannot pick up a dependency on graph theory or an application.
  let subject (mod : Name) :=
    if (`AlgorithmMath.Foundations).isPrefixOf mod then `RAMLib
    else if (`AlgorithmMath.Matrix).isPrefixOf mod then `MatrixKernels
    else if (`AlgorithmMath.Graph).isPrefixOf mod then `GraphAlgorithms
    else if (`AlgorithmMath.Bits).isPrefixOf mod then `BitComplexity
    else if (`AlgorithmMath.Discrepancy).isPrefixOf mod then `Discrepancy
    else if (`AlgorithmMath.UniformCut).isPrefixOf mod ||
        (`AlgorithmMath.NonuniformCut).isPrefixOf mod then `SparsestCut
    else mod.getRoot
  let uses (src dst : Name) :=
    src == dst || src == `AlgorithmTests || dst == `RAMLib ||
    (#[`LinearSolvers, `GraphAlgorithms, `BitComplexity, `Discrepancy, `SparsestCut].contains src &&
      dst == `MatrixKernels) ||
    (src == `GraphAlgorithms && dst == `LinearSolvers) ||
    (src == `SparsestCut && dst == `GraphAlgorithms)
  let internalModule (mod : Name) :=
    (`MatrixKernels.Operator.Internal).isPrefixOf mod ||
    #[`LinearSolvers.Plans.Invoke, `LinearSolvers.Plans.Step, `LinearSolvers.Plans.Loop,
      `GraphAlgorithms.Energy.Scan].contains mod
  let mut machine : Std.HashSet Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if #[`RealRAM, `MatrixAlgorithms.Banked, `GraphAlgorithms.Banked, `NonuniformCut.Banked].any
        (·.isPrefixOf mod) then
      throwError "Retired machine dependency {mod}"
    if #[`CslibFrontier.Computability, `Cslib.Computability, `Mathlib.Computability.TuringMachine].any
        (·.isPrefixOf mod) || data.imports.any (fun i => machine.contains i.module) then
      machine := machine.insert mod
    if mod.getRoot == `AlgorithmMath && machine.contains mod then
      throwError "Mathematical module {mod} depends on a machine"
    if !roots.contains mod.getRoot then continue
    for i in data.imports do
      let dep := i.module
      if internalModule dep && mod.getRoot != dep.getRoot then
        throwError "Use the public interface in {mod} instead of {dep}"
      if roots.contains dep || compat.contains dep ||
          (dep.getPrefix == `AlgorithmMath && mod != mod.getRoot && mod.getPrefix != `SparsestCut) then
        throwError "Use a focused import in {mod} instead of {dep}"
      if mod.getRoot == `GraphAlgorithms && dep == `LinearSolvers.Plans.NormalWork then
        throwError "Use MatrixKernels.Operator.Normal in {mod}"
      if !roots.contains dep.getRoot then continue
      if mod.getRoot == `AlgorithmMath && dep.getRoot != `AlgorithmMath then
        throwError "Mathematical module {mod} imports implementation {dep}"
      if mod != `AlgorithmMath && !uses (subject mod) (subject dep) then
        throwError "Unexpected dependency from {mod} to {dep}"
      if mod.getRoot == `SparsestCut && mod != `SparsestCut &&
          dep.getRoot == `SparsestCut &&
          ((`SparsestCut.Uniform).isPrefixOf mod != (`SparsestCut.Uniform).isPrefixOf dep) then
        throwError "Cut implementations must import shared mathematics directly in {mod}"

  -- Walk backwards from each library root along same-library edges only.
  let mut reachable : Std.HashSet Name := {}
  for root in roots do reachable := reachable.insert root
  for mod in env.header.moduleNames.reverse do
    if !reachable.contains mod then continue
    let some idx := env.getModuleIdx? mod | throwError "Missing {mod}"
    for i in env.header.moduleData[idx]!.imports do
      if mod.getRoot == i.module.getRoot then reachable := reachable.insert i.module

  let mut names : Array Name := #[]
  for root in roots ++ compat do
    let some rootIdx := env.getModuleIdx? root | throwError "Missing library {root}"
    names := names ++ env.header.moduleData[rootIdx]!.constNames
    if compat.contains root then continue
    let mut modules : Nat := 0
    let before := names.size
    for file in ← System.FilePath.walkDir root.toString do
      if file.extension == some "lean" then
        let mod := (file.withExtension "").components.foldl Name.str .anonymous
        unless reachable.contains mod do
          throwError "Missing import for {mod} in {root}"
        let some idx := env.getModuleIdx? mod | throwError "Unimported source module {mod}"
        names := names ++ env.header.moduleData[idx]!.constNames
        modules := modules + 1
    if names.size == before then throwError "No {root} declarations found"
    logInfo m!"Included {modules} {root} modules."
  for name in names do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"Audited {names.size} declarations across the project. All dependencies passed."

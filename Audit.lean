import Algorithms.Foundations
import Algorithms.Machine
import Algorithms.Matrix
import Algorithms.Solvers
import Algorithms.Graph
import Algorithms.Laplacian
import Algorithms.Discrepancy
import Algorithms.Cut
import Algorithms.Theory
import Tests
import Examples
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
  let roots := #[`Algorithms.Foundations, `Algorithms.Machine, `Algorithms.Matrix, `Algorithms.Solvers,
    `Algorithms.Graph, `Algorithms.Laplacian, `Algorithms.Discrepancy, `Algorithms.Cut,
    `Algorithms.Theory, `Tests, `Examples]
  let compat := #[`AlgorithmMath, `RAMLib, `MatrixKernels, `LinearSolvers,
    `GraphAlgorithms, `BitComplexity, `Discrepancy, `SparsestCut,
    `MatrixAlgorithms, `UniformCut, `NonuniformCut, `AlgorithmTests]
  let owner (mod : Name) := roots.find? (·.isPrefixOf mod)
  let theory (mod : Name) := (`Algorithms.Foundations).isPrefixOf mod ||
    mod.components.contains `Theory
  let uses (src dst : Name) :=
    src == dst || src == `Algorithms.Theory ||
    (#[`Tests, `Examples].contains src && dst.getRoot == `Algorithms) ||
    (dst == `Algorithms.Foundations && src.getRoot == `Algorithms) ||
    (dst == `Algorithms.Machine && src.getRoot == `Algorithms && src != `Algorithms.Foundations) ||
    (dst == `Algorithms.Matrix && #[`Algorithms.Solvers, `Algorithms.Graph, `Algorithms.Laplacian,
      `Algorithms.Discrepancy, `Algorithms.Cut].contains src) ||
    (src == `Algorithms.Laplacian && #[`Algorithms.Graph, `Algorithms.Solvers].contains dst) ||
    (src == `Algorithms.Cut && #[`Algorithms.Graph, `Algorithms.Laplacian].contains dst)
  let internalModule (mod : Name) :=
    (`Algorithms.Matrix.Operator.Internal).isPrefixOf mod ||
    #[`Algorithms.Solvers.Richardson.Invoke, `Algorithms.Solvers.Richardson.Step,
      `Algorithms.Solvers.Richardson.Loop, `Algorithms.Graph.Energy.Scan].contains mod
  let mut machine : Std.HashSet Name := {}
  let mut uniform : Std.HashSet Name := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if #[`RealRAM, `MatrixAlgorithms.Banked, `GraphAlgorithms.Banked, `NonuniformCut.Banked].any
        (·.isPrefixOf mod) then
      throwError "Retired machine dependency {mod}"
    if #[`CslibFrontier.Computability, `Cslib.Computability, `Mathlib.Computability.TuringMachine].any
        (·.isPrefixOf mod) || data.imports.any (fun i => machine.contains i.module) then
      machine := machine.insert mod
    let some src := owner mod | continue
    if theory mod && machine.contains mod then
      throwError "Mathematical module {mod} depends on a machine"
    if (`Algorithms.Laplacian.Factor.Uniform).isPrefixOf mod ||
        mod == `Algorithms.Laplacian.Solve.Program ||
        data.imports.any (fun i => uniform.contains i.module) then
      uniform := uniform.insert mod
      if #[`Algorithms.Laplacian.Factor.Common, `Algorithms.Laplacian.Factor.LowDegree,
          `Algorithms.Laplacian.Results.LowDegree].any (·.isPrefixOf mod) then
        throwError "{mod} depends on the uniform pivot implementation"
    for i in data.imports do
      let dep := i.module
      if compat.contains dep || (roots.contains dep && mod != `Algorithms.Theory) then
        throwError "Use a focused import in {mod} instead of {dep}"
      let some dst := owner dep | continue
      if internalModule dep && src != dst then
        throwError "Use the public interface in {mod} instead of {dep}"
      if #[`Algorithms.Graph, `Algorithms.Laplacian].contains src &&
          dep == `Algorithms.Solvers.Richardson.NormalWork then
        throwError "Use Algorithms.Matrix.Operator.Normal in {mod}"
      if theory mod && !theory dep then
        throwError "Mathematical module {mod} imports implementation {dep}"
      if !uses src dst then
        throwError "Unexpected dependency from {mod} to {dep}"
      if src == `Algorithms.Cut && dst == src then
        for branch in #[`Algorithms.Cut.Uniform, `Algorithms.Cut.Nonuniform] do
          if branch.isPrefixOf dep && !branch.isPrefixOf mod &&
              !#[src, `Algorithms.Cut.Theory].contains mod then
            throwError "Use Cut.Common in {mod} instead of {dep}"

  -- Every source must be reachable within its own subject. Check coverage
  -- of the independent mathematics entry point separately.
  let mut reachable : Std.HashSet Name := {}
  let mut math : Std.HashSet Name := {`Algorithms.Theory}
  for root in roots do reachable := reachable.insert root
  for mod in env.header.moduleNames.reverse do
    let some src := owner mod | continue
    let some idx := env.getModuleIdx? mod | throwError "Missing {mod}"
    if theory mod && !math.contains mod then throwError "Algorithms.Theory omits {mod}"
    for i in env.header.moduleData[idx]!.imports do
      if reachable.contains mod && owner i.module == some src then
        reachable := reachable.insert i.module
      if math.contains mod then math := math.insert i.module

  let mut names : Array Name := #[]
  for root in roots ++ compat do
    let some rootIdx := env.getModuleIdx? root | throwError "Missing library {root}"
    names := names ++ env.header.moduleData[rootIdx]!.constNames
    if compat.contains root || root == `Algorithms.Theory then continue
    let mut modules : Nat := 0
    let before := names.size
    for file in ← System.FilePath.walkDir (root.toString.replace "." "/") do
      if file.extension == some "lean" then
        let mod := (file.withExtension "").components.foldl Name.str .anonymous
        unless reachable.contains mod do
          throwError "Missing import for {mod} in {root}"
        let some idx := env.getModuleIdx? mod | throwError "Unimported source module {mod}"
        names := names ++ env.header.moduleData[idx]!.constNames
        modules := modules + 1
    if names.size == before && root != `Examples then throwError "No {root} declarations found"
    logInfo m!"Included {modules} {root} modules."
  for name in names do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {name}"
  logInfo m!"Audited {names.size} declarations across the project. All dependencies passed."

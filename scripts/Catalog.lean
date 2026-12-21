import Lean

/-!
Find declarations and their defining modules in the compiled public roots.
Use `lake env lean --run scripts/Catalog.lean mulVec` for a substring search.
Use `--math` to search just AlgorithmMath, or `--tests`
to add AlgorithmTests to the public roots.
With `--tsv` emit module rows (M, name, direct imports) and declaration rows
(D, module, full name, kind, type hash). Hashes are a change detector within
one Lean version. Compare types in Lean before drawing conclusions.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let libs := #[`AlgorithmMath, `RAMLib, `MatrixKernels, `LinearSolvers, `GraphAlgorithms,
    `BitComplexity, `Discrepancy, `SparsestCut, `AlgorithmTests]
  let math := args.contains "--math"
  let tests := args.contains "--tests"
  if math && tests then
    throw <| IO.userError "Choose either --math or --tests."
  let tsv := args.contains "--tsv"
  let queries := args.filter (!·.startsWith "--")
  let roots := if math then #[`AlgorithmMath]
    else if tests then libs
    else libs.filter (· != `AlgorithmTests)
  let env ← importModules (roots.map fun n => { module := n }) {}
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if !libs.contains mod.getRoot then continue
    if tsv then
      let imports := String.intercalate " " (md.imports.toList.map fun i => toString i.module)
      IO.println s!"M\t{mod}\t{imports}"
    for c in md.constants do
      if c.name.isInternal || isPrivateName c.name || c.name.hasMacroScopes then continue
      if !queries.all (fun q => c.name.toString.contains q) then continue
      let kind := match c with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .inductInfo _ => "type"
        | _ => "other"
      if tsv then IO.println s!"D\t{mod}\t{c.name}\t{kind}\t{hash c.type}"
      else IO.println s!"{mod}\t{kind} {c.name}"

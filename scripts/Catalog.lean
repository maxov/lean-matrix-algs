import Lean

/-!
Find declarations and their defining modules in the compiled public roots.
Use `lake env lean --run scripts/Catalog.lean mulVec` for a substring search.
Use `--math` to search just Theory, or `--tests`
to add Tests and Examples to the public roots.
With `--tsv` emit module rows (M, name, direct imports) and declaration rows
(D, module, full name, kind, type hash). Hashes are a change detector within
one Lean version. Compare types in Lean before drawing conclusions.
With `--references`, also emit R rows (name, prerequisite, type or body).
Use `--all` to include private and generated internal declarations.
-/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let libs := #[`Foundations, `Computation, `Algorithms.Streams,
    `Algorithms.Structures, `Algorithms.Numerics, `Algorithms.Matrix,
    `Algorithms.Solvers, `Algorithms.Graph, `Algorithms.Laplacian,
    `Algorithms.Cut.Common, `Applications.Discrepancy, `Applications.Cut, `Applications.SDP,
    `Theory, `Tests, `Examples]
  let math := args.contains "--math"
  let tests := args.contains "--tests"
  if math && tests then
    throw <| IO.userError "Choose either --math or --tests."
  let refs := args.contains "--references"
  let tsv := refs || args.contains "--tsv"
  let visible (n : Name) := args.contains "--all" ||
    !(n.isInternal || isPrivateName n || n.hasMacroScopes)
  let queries := args.filter (!·.startsWith "--")
  let roots := if math then #[`Theory]
    else if tests then libs
    else libs.filter (fun m => m != `Tests && m != `Examples)
  let env ← importModules (roots.map fun n => { module := n }) {}
  let mut localNames : NameSet := {}
  if refs then
    for mod in env.header.moduleNames, md in env.header.moduleData do
      if libs.any (·.isPrefixOf mod) then
        for c in md.constants do
          if visible c.name then localNames := localNames.insert c.name
  for mod in env.header.moduleNames, md in env.header.moduleData do
    if !libs.any (·.isPrefixOf mod) then continue
    if tsv then
      let imports := String.intercalate " " (md.imports.toList.map fun i => toString i.module)
      IO.println s!"M\t{mod}\t{imports}"
    for c in md.constants do
      if !visible c.name then continue
      if !queries.all (fun q => c.name.toString.contains q) then continue
      let kind := match c with
        | .thmInfo _ => "theorem"
        | .defnInfo _ => "def"
        | .inductInfo _ => "type"
        | _ => "other"
      if tsv then IO.println s!"D\t{mod}\t{c.name}\t{kind}\t{hash c.type}"
      else IO.println s!"{mod}\t{kind} {c.name}"
      if refs then
        let emit (part : String) (expr : Expr) : IO Unit := do
          for n in expr.getUsedConstantsAsSet do
            if n != c.name && localNames.contains n then
              IO.println s!"R\t{c.name}\t{n}\t{part}"
        emit "type" c.type
        if let some value := c.value? (allowOpaque := true) then emit "body" value

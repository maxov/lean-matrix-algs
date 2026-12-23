import Lean
import Computation

/-! Detect exact copies of imported CSLib declarations. Compare public theorem
statements and both the types and bodies of public definitions. A different
encoding or a differently stated lemma still needs review by its author. -/
open Lean

private def candidate (env : Environment) (c : ConstantInfo) : Bool :=
  (c.isTheorem || c.isDefinition) && !c.name.isInternal && !isPrivateName c.name &&
    !c.name.hasMacroScopes && !Meta.isMatcherCore env c.name

private def levels (c : ConstantInfo) : List Level :=
  (List.range c.levelParams.length).map fun i => .param (.num `univ i)

private def signature (c : ConstantInfo) := c.instantiateTypeLevelParams (levels c)

private def body (c : ConstantInfo) :=
  c.value?.map fun e => e.instantiateLevelParams c.levelParams (levels c)

run_cmd do
  let env ← getEnv
  let mut upstream : Std.HashMap Expr (Array ConstantInfo) := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless #[`CslibFrontier, `Cslib].any (·.isPrefixOf mod) do continue
    for c in data.constants do
      if !candidate env c then continue
      let key := signature c
      upstream := upstream.insert key ((upstream.getD key #[]).push c)
  if upstream.isEmpty then throwError "No CSLib declarations found"
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Computation).isPrefixOf mod do continue
    for c in data.constants do
      if !candidate env c then continue
      count := count + 1
      for old in upstream.getD (signature c) #[] do
        -- The same on-demand equation can appear in multiple modules.
        if c.name == old.name then continue
        if (c.isTheorem && old.isTheorem) ||
            (c.isDefinition && old.isDefinition && (body c).isSome && body c == body old) then
          throwError "{mod} declares {c.name} duplicating {old.name}"
  if count == 0 then throwError "No Computation declarations found"
  logInfo m!"Checked {count} declarations against imported CSLib and Frontier."

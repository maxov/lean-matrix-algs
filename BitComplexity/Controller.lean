import BitComplexity.StackStep
import BitComplexity.BitDot

/-! A finite transition table for signed streaming multiplication.
The order of work tapes is x, y, positive, negative, reversed y,
reversed accumulator. Only the sign selects a physical accumulator. -/
namespace BitComplexity.Bit
open Turing Stack
noncomputable section

inductive Stage where
  | ready
  | readX (f : Bool)
  | readY (f : Bool)
  | multiply (f : Bool)
  | adding (f c : Bool)
  | restoreY (f : Bool)
  | restoreA (f : Bool)
  deriving Fintype

abbrev E := Edit Symbol
abbrev Transition := Next 6 Symbol Stage

def push (b : Bool) : E := .push (.digit b)

def act (f : Bool) (s : Stage) (x y a u v : E := .keep) (shift : SignType := 0) :
    Transition :=
  ⟨shift,![x,y,if f then .keep else a,if f then a else .keep,u,v],some s,none⟩

def finishRun : Transition := ⟨0,fun _ => .keep,none,none⟩

def headBit : Option Symbol → Option Bool
  | some (.digit b) => some b
  | _ => none

def controller : Table 6 Symbol Stage := fun q input h =>
  let x := headBit (h 0)
  let y := headBit (h 1)
  let a := fun f : Bool => headBit (if f then h 3 else h 2)
  match q with
  | .ready =>
    match input with
    | some (.signs u v) => act false (.readX (u ^^ v)) (shift := 1)
    | _ => finishRun
  | .readX f =>
    match input with
    | some (.digit b) => act f (.readX f) (push b) (shift := 1)
    | some .sep => act f (.readY f) (shift := 1)
    | _ => finishRun
  | .readY f =>
    match input with
    | some (.digit b) => act f (.readY f) .keep (push b) (shift := 1)
    | some .sep => act f (.multiply f) (shift := 1)
    | _ => finishRun
  | .multiply f =>
    match x,y with
    | none,none => act f .ready
    | none,some _ => act f (.multiply f) .keep .pop
    | some false,_ => act f (.multiply f) .pop (push false)
    | some true,_ => act f (.adding f false) .pop
  | .adding f c =>
    match y,a f with
    | none,none => act f (.restoreY f) (v := if c then push true else .keep)
    | some b,none => act f (.adding f (carry b false c)) .keep .pop .keep (push b)
        (push (low b false c))
    | none,some d => act f (.adding f (carry false d c)) .keep .keep .pop .keep
        (push (low false d c))
    | some b,some d => act f (.adding f (carry b d c)) .keep .pop .pop (push b)
        (push (low b d c))
  | .restoreY f =>
    match headBit (h 4) with
    | some b => act f (.restoreY f) .keep (push b) .keep .pop
    | none => act f (.restoreA f)
  | .restoreA f =>
    match headBit (h 5) with
    | some b => act f (.restoreA f) .keep .keep (push b) .keep .pop
    | none => act f (.multiply f) .keep (push false)

@[simp] theorem silent (s : Stage) (input : Option Symbol) (h : Fin 6 → Option Symbol) :
    (controller s input h).output = none := by
  cases s <;> simp only [controller] <;> split <;> rfl

def tm := machine .ready controller

example : Finite (Control 6 Symbol Stage) := by infer_instance

end
end BitComplexity.Bit

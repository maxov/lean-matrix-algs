import Algorithms.Machine.Compilation.Basic

/-! Compile routing to finitely many CSLib control states. The label
type of each fragment depends only on the fixed code. A continuation
connects the last edit directly to the next fragment without a jump. -/
namespace BitComplexity.Wire
noncomputable section

abbrev Row (Q : Type) := (Fin 3 → Option Bool) → Stack.Next 3 Bool Q

structure Fragment where
  Labels : Type
  finite : Fintype Labels
  place : {Q : Type} → (Labels → Q) → Q → Q × (Labels → Row Q)

attribute [instance] Fragment.finite

variable {Q : Type}

def edits (q : Q) (d l r : Stack.Edit Bool) : Stack.Next 3 Bool Q :=
  ⟨0,![d,l,r],some q,none⟩

def send (m : Route) (yes no : Q) : Row Q := fun h =>
  let b := (h 0).getD false
  edits (if b then yes else no) .pop
    (if m = .left ∨ m = .both then .push b else .keep)
    (if m = .right ∨ m = .both then .push b else .keep)

def drain (here next : Q) : Row Q := fun h =>
  match h 1,h 2 with
  | some b,_ => edits here (.push b) .pop .keep
  | _,some b => edits here (.push b) .keep .pop
  | _,_ => edits next .keep .keep .keep

namespace Fragment

def empty : Fragment :=
  ⟨Empty,inferInstance,fun _ k => (k,Empty.elim)⟩

def single (f : {Q : Type} → Q → Q → Row Q) : Fragment :=
  ⟨Unit,inferInstance,fun l k => (l (),fun _ => f (l ()) k)⟩

def seq (p q : Fragment) : Fragment :=
  ⟨p.Labels ⊕ q.Labels,inferInstance,fun l k =>
    let b := q.place (l ∘ Sum.inr) k
    let a := p.place (l ∘ Sum.inl) b.1
    (a.1,Sum.elim a.2 b.2)⟩

def branch (p q : Fragment) : Fragment :=
  ⟨Option (p.Labels ⊕ q.Labels),inferInstance,fun l k =>
    let a := p.place (fun i => l (some (.inl i))) k
    let b := q.place (fun i => l (some (.inr i))) k
    (l none,fun
      | none => send .discard a.1 b.1
      | some i => Sum.elim a.2 b.2 i)⟩

def loop (m : Route) (p : Fragment) : Fragment :=
  ⟨Option p.Labels,inferInstance,fun l k =>
    let a := p.place (l ∘ some) (l none)
    (l none,fun
      | none => send m a.1 k
      | some i => a.2 i)⟩

end Fragment

end
end BitComplexity.Wire

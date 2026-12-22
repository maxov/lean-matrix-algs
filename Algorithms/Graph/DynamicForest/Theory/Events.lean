import Algorithms.Graph.DynamicForest.Theory.Splice

/-! Access, link and cut traces. Before changing the parent relation
expose the parent endpoint. Each operation costs one plus the
number of preferred-child changes. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {q D : V → V → Prop}

inductive Event (V : Type)
  | expose (s : V)
  | link (u v : V)
  | cut (u v : V)

def Event.focus : Event V → V
  | .expose s => s
  | .link _ v | .cut _ v => v

def Event.next (p : V → V → Prop) : Event V → V → V → Prop
  | .expose _ => p
  | .link u v => fun x y => p x y ∨ x = u ∧ y = v
  | .cut u v => fun x y => p x y ∧ ¬(x = u ∧ y = v)

inductive Legal : (V → V → Prop) → List (Event V) → Prop
  | done {p : V → V → Prop} (h : Rooted p) : Legal p []
  | expose {p : V → V → Prop} {xs : List (Event V)} (s : V) (rest : Legal p xs) : Legal p (.expose s :: xs)
  | link {p q : V → V → Prop} {u v : V} {xs : List (Event V)} (e : Splice p q u v) (rest : Legal q xs) :
      Legal p (.link u v :: xs)
  | cut {p q : V → V → Prop} {u v : V} {xs : List (Event V)} (e : Splice p q u v) (rest : Legal p xs) :
      Legal q (.cut u v :: xs)

theorem Legal.rooted {xs : List (Event V)} (l : Legal p xs) : Rooted p := by
  induction l with
  | done h => exact h
  | expose _ _ ih => exact ih
  | link e => exact e.before
  | cut e => exact e.after

theorem Splice.link_eq (e : Splice p q u v) : (Event.link u v).next p = q :=
  funext fun _ => funext fun _ => propext (e.edit _ _).symm

theorem Splice.cut_eq (e : Splice p q u v) : (Event.cut u v).next q = p := by
  funext a b
  simp only [Event.next,e.edit]
  have rt := e.root b
  apply propext
  grind

variable [Fintype V]

def edits (p D : V → V → Prop) : List (Event V) → ℕ
  | [] => 0
  | a::xs =>
    let L := access p D a.focus
    1 + changes D L + edits (a.next p) L xs

theorem Legal.edits_le {xs : List (Event V)} (l : Legal p xs) (d : Preferred p D)
    {b : ℕ} (size : Fintype.card V < 2^b) :
    edits p D xs ≤ xs.length * (1+3*b) + potential p D := by
  induction l generalizing D with
  | done => exact Nat.zero_le _
  | expose s rest ih =>
    have h := d.amortized rest.rooted s size
    have a := ih (d.expose rest.rooted s)
    simp only [edits,Event.focus,Event.next,List.length_cons]
    rw [Nat.succ_mul]
    omega
  | @link p q u v xs e rest ih =>
    have h := d.amortized e.before v size
    have a := ih (e.link d)
    have z := e.link_budget D size
    simp only [edits,Event.focus,e.link_eq,List.length_cons]
    rw [Nat.succ_mul]
    omega
  | @cut p q u v xs e rest ih =>
    have h := d.amortized e.after v size
    have a := ih (e.cut d)
    have z := e.cut_budget D size
    simp only [edits,Event.focus,e.cut_eq,List.length_cons]
    rw [Nat.succ_mul]
    omega

end GraphAlgorithms.DynamicForest

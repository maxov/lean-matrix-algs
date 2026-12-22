module
public import Algorithms.Foundations.Sequence.Buckets

/-! A single next-pointer table for disjoint keyed stacks. Popping a
stack only changes the directory. The next pointers remain valid. -/
@[expose] public section
namespace RAMLib.Sequence.Buckets
variable {α β : Type} {next other : β → Option β} {xs : List β}
    {q : Buckets α β} {i : β} {v : α}

def Chain (next : β → Option β) : List β → Prop
  | [] => True
  | i::xs => next i = xs.head? ∧ Chain next xs

def Linked (q : Buckets α β) (next : β → Option β) := ∀ v, Chain next (q v)

theorem Chain.keep (ok : Chain next xs) (eq : ∀ i ∈ xs, other i = next i) :
    Chain other xs := by
  induction xs with
  | nil => trivial
  | cons i xs ih =>
    exact ⟨(eq i (.head _)).trans ok.1,ih ok.2 (fun x m => eq x (.tail _ m))⟩

theorem Chain.tail (ok : Chain next xs) : Chain next xs.tail := by
  cases xs with
  | nil => trivial
  | cons i xs => exact ok.2

theorem Linked.read (ok : q.Linked next) (head : q v = i::xs) :
    next i = xs.head? := by
  have chain := ok v
  rw [head] at chain
  exact chain.1

variable [DecidableEq α]

theorem Linked.pop (ok : q.Linked next) (v : α) : (q.pop v).Linked next := by
  intro u
  by_cases h : u = v
  · subst u
    simpa [Buckets.pop] using (ok v).tail
  simpa [Buckets.pop,h] using ok u

variable [DecidableEq β]

def pointers (key : β → α) : List β → β → Option β
  | [] => fun _ => none
  | i::xs => Function.update (pointers key xs) i ((group key xs) (key i)).head?

theorem linked_group (key : β → α) (nd : xs.Nodup) :
    (group key xs).Linked (pointers key xs) := by
  induction xs with
  | nil => intro; trivial
  | cons i xs ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp nd
    have old (v : α) : Chain (pointers key (i::xs)) (group key xs v) := by
      apply (ih nd v).keep
      intro j m
      have ne : j ≠ i := fun eq => off (eq ▸ ((group_spec key xs nd).mem v j |>.mp m).1)
      simp [pointers,ne]
    intro v
    by_cases h : v = key i
    · subst v
      rw [group,Function.update_self]
      exact ⟨by simp [pointers],old _⟩
    rw [group,Function.update_of_ne h]
    exact old v

end RAMLib.Sequence.Buckets

module
public import Mathlib.Data.List.Basic

/-! Scatter payloads to keyed stacks in a single pass. For distinct
payloads, popping the first item deletes exactly that item from the
represented relation. -/
@[expose] public section
namespace RAMLib.Sequence
variable {α β : Type} [DecidableEq α]

abbrev Buckets (α β : Type) := α → List β

namespace Buckets

def group (key : β → α) : List β → Buckets α β
  | [] => fun _ => []
  | i::xs =>
    let b := group key xs
    Function.update b (key i) (i::b (key i))

def pop (a : Buckets α β) (v : α) : Buckets α β :=
  Function.update a v (a v).tail

structure Stores (a : Buckets α β) (active : β → Prop) (key : β → α) : Prop where
  unique : ∀ v, (a v).Nodup
  mem : ∀ v x, x ∈ a v ↔ active x ∧ key x = v

variable {a : Buckets α β} {key : β → α} {active : β → Prop} {v : α} {i : β}

theorem group_spec (key : β → α) (xs : List β) (nd : xs.Nodup) :
    Stores (group key xs) (fun i => i ∈ xs) key := by
  induction xs with
  | nil => exact ⟨by simp [group],by simp [group]⟩
  | cons x xs ih =>
    obtain ⟨off,unique⟩ := List.nodup_cons.mp nd
    have ok := ih unique
    constructor
    · intro v
      by_cases h : v = key x
      · subst v; simp [group,ok.unique,ok.mem,off]
      simp [group,h,ok.unique]
    · intro v i
      by_cases h : v = key x
      · subst v; simp [group,ok.mem]; grind
      simp [group,h,ok.mem]; grind

omit [DecidableEq α] in
theorem Stores.change (p : a.Stores active key) {new : β → Prop} {k : β → α}
    (same : ∀ i, new i ↔ active i) (keep : ∀ i, new i → k i = key i) :
    Stores a new k := by
  refine ⟨p.unique,fun v i => ?_⟩
  rw [p.mem,← same]
  exact and_congr_right fun h => by rw [keep i h]

theorem Stores.pop (p : a.Stores active key) {tail : List β} (head : a v = i::tail) :
    Stores (a.pop v) (fun j => active j ∧ j ≠ i) key := by
  have ok := p.unique v
  rw [head,List.nodup_cons] at ok
  have here := ((p.mem v i).mp (by rw [head]; simp)).2
  constructor
  · intro u
    by_cases eq : u = v
    · subst u; simpa [Buckets.pop,head] using ok.2
    simp [Buckets.pop,eq,p.unique]
  · intro u j
    by_cases eq : u = v
    · subst u
      have iff := p.mem v j
      rw [head,List.mem_cons] at iff
      simp only [Buckets.pop,Function.update_self,head,List.tail_cons]
      grind
    simp [Buckets.pop,eq,p.mem]
    grind

end Buckets
end RAMLib.Sequence

module
public import Algorithms.Foundations.Sequence.Shelf

/-! Read the top of a path by following the rightmost child at each
level. Lazy tags do not affect the payload. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

namespace Raw

def last : {h : ℕ} → Raw α h → α
  | 0,.leaf x => x.1
  | _+1,.two _ _ _ _ b => b.last
  | _+1,.three _ _ _ _ _ c => c.last

theorem last_spec (t : Raw α h) : (t.items.map Prod.fst).getLast? = some t.last := by
  induction t with
  | leaf => rfl
  | two _ _ d a b _ ih =>
    have f : Prod.fst ∘ offset (α := α) d = Prod.fst := rfl
    simp only [items,List.map_map,f,List.map_append,List.getLast?_append,ih,last]
    rfl
  | three _ _ d a b c _ _ ih =>
    have f : Prod.fst ∘ offset (α := α) d = Prod.fst := rfl
    simp only [items,List.map_map,f,List.map_append,List.getLast?_append,ih,last]
    rfl

end Raw

def Rope.last? : Rope α → Option α
  | .empty => none
  | .full t => some t.tree.val.last

theorem Rope.last_spec (r : Rope α) : r.keys.getLast? = r.last? := by
  cases r with
  | empty => rfl
  | full t => exact t.tree.val.last_spec

end RAMLib.Sequence

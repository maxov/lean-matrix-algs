module
public import Algorithms.Foundations.Sequence.Splice

/-! Split off a suffix, query the prefix minimum, apply a uniform shift
determined by that minimum, then rejoin. An empty prefix has no winner.
The caller can use the second minimum to find an exhausted edge. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

open Rope

structure Adjustment (α : Type) where
  store : Shelf α
  path : Rope α
  before : Option (α × ℝ)
  after : Option (α × ℝ)

def Best (x : Option (α × ℝ)) (xs : List (α × ℝ)) :=
  match x with
  | none => xs = []
  | some a => Minimum a xs

namespace Shelf
variable [DecidableEq α] {s : Shelf α} {r : Rope α} {w : ℕ}

def adjust (s : Shelf α) (r : Rope α) (i : ℕ) (δ : Option (α × ℝ) → ℝ) :
    Adjustment α :=
  let (a,z) := s.split r i
  let m := z.left.minimum?
  let l := z.left.shift (δ m)
  let (b,t) := (a.save l).join l z.right
  ⟨b,t,m,l.minimum?⟩

theorem adjust_spec (ok : s.Holds r) (nd : r.keys.Nodup)
    {xs ys : List (α × ℝ)} {i : ℕ} (eq : r.items = xs ++ ys)
    (pos : i = xs.length) (fit : r.items.length < 2^w) (δ : Option (α × ℝ) → ℝ) :
    let out := s.adjust r i δ
    let prefixItems := xs.map (offset (δ out.before))
    Best out.before xs ∧ Best out.after prefixItems ∧
    out.path.items = prefixItems ++ ys ∧ out.path.keys = r.keys ∧
    out.store.Holds out.path ∧ s.Keeps out.store r.keys := by
  let z := r.chop i
  let a := (s.split r i).1
  let d := δ z.left.minimum?
  let l := z.left.shift d
  obtain ⟨e,f,hl,hr,keep⟩ := split_spec ok nd eq pos fit
  change z.left.items = _ at e
  change z.right.items = _ at f
  change a.Holds z.left at hl
  change a.Holds z.right at hr
  have kl : l.keys = z.left.keys := keys_shift ..
  have cut : z.left.keys ++ z.right.keys = r.keys := by simp [keys,e,f,eq]
  have same : l.keys ++ z.right.keys = r.keys := by rw [kl,cut]
  have dis := (List.nodup_append.mp (same.symm ▸ nd :
    (l.keys ++ z.right.keys).Nodup)).2.2
  have saved := hr.save (l := l) fun x hx m => dis x m x hx rfl
  have bound : (l.items ++ z.right.items).length < 2^w := by
    rw [eq,List.length_append] at fit
    simpa only [l,List.length_append,shift_items,List.length_map,e,f] using fit
  obtain ⟨joined,ht,rest⟩ := join_spec (hl.shift d) saved (same.symm ▸ nd) bound
  have el : l.items = xs.map (offset d) := by rw [← e]; exact shift_items ..
  have ek : ((a.save l).join l z.right).2.keys = r.keys := by
    change ((a.save l).join l z.right).2.items = l.items ++ z.right.items at joined
    simp only [keys,joined,List.map_append]
    exact same
  refine ⟨e ▸ (show Best z.left.minimum? z.left.items from z.left.minimum_spec),
    el ▸ (show Best l.minimum? l.items from l.minimum_spec),
    joined.trans (congrArg₂ List.append el f),ek,ht,?_⟩
  intro o ho sep
  have sep' : ∀ x ∈ o.keys, x ∉ l.keys ++ z.right.keys := by rwa [same]
  exact rest ((keep ho sep).save fun x hx m => sep' x hx (List.mem_append_left _ m)) sep'

end Shelf
end RAMLib.Sequence

namespace RAMLib.Sequence
variable {α : Type}

/-- The largest increment allowed by a budget and an optional upper bound. -/
def capBy (k : ℝ) : Option (α × ℝ) → ℝ
  | none => k
  | some (_,w) => min k w

def zeroKey : Option (α × ℝ) → Option α
  | none => none
  | some (x,d) => if d = 0 then some x else none

theorem Tree.best_shift {h : ℕ} (x : Tree α h) (d : ℝ) :
    (x.shift d).best = offset d x.best := by
  obtain ⟨t,ok⟩ := x
  cases t <;> rfl

theorem Rope.minimum_shift (r : Rope α) (d : ℝ) :
    (r.shift d).minimum? = r.minimum?.map (offset d) := by
  cases r <;> simp [minimum?,shift,pack,Tree.best_shift]

end RAMLib.Sequence

module
public import Algorithms.Foundations.Sequence.Divide

/-! Public interface for indexed paths. Each operation returns the exact
sequence(s) and a list of parent-table writes, including root markers.
The frame guarantee permits unrelated paths in the same table. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

namespace Rope
open Guide
variable {g : Guide α} {l r : Rope α}

theorem Indexed.ready (ok : Indexed g r) : Ready g r := by
  cases r with
  | empty => trivial
  | full => exact ok.1

theorem Indexed.frame {a : Guide α} (ok : Indexed g r)
    (same : ∀ n, ∀ x ∈ r.keys, a n x = g n x) : Indexed a r := by
  cases r with
  | empty => trivial
  | full t => exact ⟨ok.ready.frame same,(same _ _ t.tree.key_mem).trans ok.2⟩

@[simp] theorem keys_shift (r : Rope α) (d : ℝ) : (r.shift d).keys = r.keys := by
  simp only [keys,shift_items,List.map_map]
  rfl

theorem Indexed.shift (ok : Indexed g r) (d : ℝ) : Indexed g (r.shift d) := by
  cases r with
  | empty => trivial
  | full t => exact ⟨(inner_shift ..).mpr ok.1,by rw [Tree.key_shift]; exact ok.2⟩

def root? : Rope α → Option (ℕ × α)
  | .empty => none
  | .full t => some (t.height,t.tree.key)

@[simp] theorem root_shift (r : Rope α) (d : ℝ) : (r.shift d).root? = r.root? := by
  cases r with
  | empty => rfl
  | full t => simp [shift,pack,root?]

theorem Indexed.locate (ok : Indexed g r) {xs ys : List (α × ℝ)} {x : α} {d : ℝ} {w : ℕ}
    (eq : r.items = xs ++ (x,d)::ys) (fit : r.items.length < 2^w) :
    let c := seek g w 0 x
    r.root? = some (c.height,c.key) ∧ c.index = xs.length := by
  cases r with
  | empty => simp at eq
  | full t =>
    have loc : t.tree.keys[xs.length]? = some x := by
      change (List.map Prod.fst (full t).items)[xs.length]? = _
      rw [eq,List.map_append,List.getElem?_append_right (by simp)]
      simp
    rw [Root.locate ok loc fit]
    exact ⟨rfl,rfl⟩

def fuse (l r : Rope α) : Rope α × Log α :=
  let (z,u) := link l r
  (z,u ++ z.mark)

def chop (r : Rope α) (i : ℕ) : Cut α := match r with
  | .empty => ⟨.empty,.empty,[],[]⟩
  | .full a => Cut.divide a.tree i

theorem mark_le (r : Rope α) : r.mark.length ≤ 1 := by cases r <;> simp [mark]

variable [DecidableEq α]

theorem fuse_spec (hl : Ready g l) (hr : Ready g r) {w : ℕ}
    (fit : (l.items ++ r.items).length < 2^w) :
    let z := fuse l r
    z.1.items = l.items ++ r.items ∧ Plan g (l.keys ++ r.keys) z.2 (fun a => Indexed a z.1) ∧
    z.2.length ≤ 4*(w+2)+1 := by
  obtain ⟨eq,ok,le⟩ := link_spec hl hr
  have k := ok.close
  have e : (link l r).1.keys = l.keys ++ r.keys := by rw [eq,cat_keys]
  rw [e] at k
  refine ⟨?_,k,?_⟩
  · simp [fuse,eq]
  · simp only [fuse,List.length_append]
    have := cat_cost l r fit
    have := mark_le (link l r).1
    omega

end Rope

def Cut.log (z : Cut α) := (z.first ++ z.left.mark) ++ (z.second ++ z.right.mark)

namespace Rope
open Guide
variable [DecidableEq α] {g : Guide α} {r : Rope α}

theorem chop_correct (ok : Ready g r) (nd : r.keys.Nodup)
    {i w : ℕ} (pos : i ≤ r.items.length) (fit : r.items.length < 2^w) :
    Cut.Correct g (r.chop i) (r.divide i) := by
  have spec : Cut.Spec g (r.chop i) (r.divide i) := by
    cases r with
    | empty =>
      have a : Installs g .empty [] := Ready.keep (r := .empty) trivial
      exact fun _ _ => ⟨rfl,rfl,a,a,by simp [chop,divide]⟩
    | full t => exact Cut.divide_spec ok i
  have keys_eq : (r.divide i).left.keys ++ (r.divide i).right.keys = r.keys := by
    rw [keys,keys,← List.map_append,(r.divide_spec i pos fit).same]; rfl
  rw [← keys_eq] at nd
  exact spec (List.nodup_append.mp nd).1 (List.nodup_append.mp nd).2.1

theorem chop_spec (ok : Ready g r) (nd : r.keys.Nodup)
    {xs ys : List (α × ℝ)} {i w : ℕ} (eq : r.items = xs ++ ys)
    (atPos : i = xs.length) (fit : r.items.length < 2^w) :
    let z := r.chop i
    z.left.items = xs ∧ z.right.items = ys ∧
    Plan g r.keys z.log (fun a => Indexed a z.left ∧ Indexed a z.right) ∧
    z.log.length ≤ 4*splitCost w+2 := by
  have valid := chop_correct ok nd (i := i) (by rw [atPos,eq,List.length_append]; omega) fit
  obtain ⟨l,rhs,_⟩ := cut_at r eq atPos fit
  have keys_eq : (r.divide i).left.keys ++ (r.divide i).right.keys = r.keys := by
    simp [keys,l,rhs,eq]
  have plans := valid.first.close.both valid.second.close
  rw [← valid.left,← valid.right] at keys_eq
  rw [keys_eq] at plans
  refine ⟨(congrArg items valid.left).trans l,(congrArg items valid.right).trans rhs,plans,?_⟩
  simp only [Cut.log,List.length_append]
  have := valid.work
  have := mark_le (r.chop i).left
  have := mark_le (r.chop i).right
  omega

end Rope
end RAMLib.Sequence

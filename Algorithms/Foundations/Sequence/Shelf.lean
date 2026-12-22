module
public import Algorithms.Foundations.Sequence.Table

/-! A collection of indexed sequences, with a root table addressed by
the winning payload. Only active records are constrained. The caller
can reuse obsolete slots without clearing them first. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

open Guide Rope

structure Shelf (α : Type) where
  guide : Guide α
  roots : α → Rope α

namespace Shelf
variable {s : Shelf α} {l r : Rope α} {w : ℕ}

structure Holds (s : Shelf α) (r : Rope α) : Prop where
  index : Indexed s.guide r
  stored : ∀ ⦃h x⦄, r.root? = some (h,x) → s.roots x = r

theorem Holds.empty (s : Shelf α) : s.Holds .empty := ⟨trivial,by simp [root?]⟩

def fetch (s : Shelf α) (w : ℕ) (x : α) : Rope α × ℕ :=
  let c := seek s.guide w 0 x
  (s.roots c.key,c.index)

theorem Holds.fetch_at (ok : s.Holds r) {xs ys : List (α × ℝ)} {x : α} {d : ℝ}
    (eq : r.items = xs ++ (x,d)::ys) (fit : r.items.length < 2^w) :
    s.fetch w x = (r,xs.length) := by
  obtain ⟨e,i⟩ := ok.index.locate eq fit
  exact Prod.ext (ok.stored e) i

theorem Holds.fetch_mem (ok : s.Holds r) {x : α} (mem : x ∈ r.keys)
    (fit : r.items.length < 2^w) : (s.fetch w x).1 = r := by
  obtain ⟨⟨x,d⟩,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem m
  rw [ok.fetch_at eq fit]

theorem root_mem {x : α} (eq : r.root? = some (h,x)) : x ∈ r.keys := by
  cases r with
  | empty => cases eq
  | full t =>
    obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact t.tree.key_mem

variable [DecidableEq α]

def save (s : Shelf α) (r : Rope α) : Shelf α :=
  match r.root? with
  | none => s
  | some (_,x) => { s with roots := fun y => if y = x then r else s.roots y }

def applyLog (s : Shelf α) (u : Log α) : Shelf α := { s with guide := run s.guide u }

@[simp] theorem save_guide (s : Shelf α) (r : Rope α) : (s.save r).guide = s.guide := by
  unfold save; split <;> rfl

theorem saved (idx : Indexed s.guide r) : (s.save r).Holds r := by
  refine ⟨by rwa [save_guide],?_⟩
  intro h x e
  simp [save,e]

theorem Holds.save (ok : s.Holds r) (sep : ∀ x ∈ r.keys, x ∉ l.keys) :
    (s.save l).Holds r := by
  refine ⟨by rw [save_guide]; exact ok.index,?_⟩
  intro h x e
  unfold Shelf.save
  split
  · exact ok.stored e
  next n y eq =>
    have ne : x ≠ y := fun a => sep x (root_mem e) (a.symm ▸ root_mem eq)
    simp [ne,ok.stored e]

theorem Holds.applyLog (ok : s.Holds r) {u : Log α} {xs : List α}
    (inside : Within u xs) (sep : ∀ x ∈ r.keys, x ∉ xs) : (s.applyLog u).Holds r :=
  ⟨ok.index.frame (fun n _ hx => inside.outside (sep _ hx) _ n),ok.stored⟩

theorem Holds.shift (ok : s.Holds r) (d : ℝ) : (s.save (r.shift d)).Holds (r.shift d) :=
  saved (ok.index.shift d)

def split (s : Shelf α) (r : Rope α) (i : ℕ) : Shelf α × Cut α :=
  let z := r.chop i
  (((s.applyLog z.log).save z.left).save z.right,z)

def join (s : Shelf α) (l r : Rope α) : Shelf α × Rope α :=
  let (z,u) := fuse l r
  ((s.applyLog u).save z,z)

def Keeps (s a : Shelf α) (xs : List α) :=
  ∀ ⦃r⦄, s.Holds r → (∀ x ∈ r.keys, x ∉ xs) → a.Holds r

theorem split_spec (ok : s.Holds r) (nd : r.keys.Nodup)
    {xs ys : List (α × ℝ)} {i : ℕ} (eq : r.items = xs ++ ys)
    (atPos : i = xs.length) (fit : r.items.length < 2^w) :
    let (a,z) := s.split r i
    z.left.items = xs ∧ z.right.items = ys ∧ a.Holds z.left ∧ a.Holds z.right ∧
    s.Keeps a r.keys := by
  obtain ⟨e,f,p,_⟩ := chop_spec ok.index.ready nd eq atPos fit
  obtain ⟨hl,hr⟩ := p.done nd
  have k : r.keys = (r.chop i).left.keys ++ (r.chop i).right.keys := by simp [keys,e,f,eq]
  have dis := (List.nodup_append.mp (k ▸ nd :
    ((r.chop i).left.keys ++ (r.chop i).right.keys).Nodup)).2.2
  refine ⟨e,f,(saved (s := s.applyLog (r.chop i).log) hl).save
    (fun x hx m => dis x hx x m rfl),saved ?_,?_⟩
  · rw [save_guide]; exact hr
  · intro t ht sep
    refine ((ht.applyLog p.withinKeys sep).save ?_).save ?_
    · exact fun x hx m => sep x hx (k.symm ▸ List.mem_append_left _ m)
    · exact fun x hx m => sep x hx (k.symm ▸ List.mem_append_right _ m)

theorem join_spec (a : s.Holds l) (b : s.Holds r) (nd : (l.keys ++ r.keys).Nodup)
    (fit : (l.items ++ r.items).length < 2^w) :
    let (t,z) := s.join l r
    z.items = l.items ++ r.items ∧ t.Holds z ∧ s.Keeps t (l.keys ++ r.keys) := by
  obtain ⟨eq,p,_⟩ := fuse_spec a.index.ready b.index.ready fit
  refine ⟨eq,saved (s := s.applyLog (fuse l r).2) (p.done nd),?_⟩
  intro u hu sep
  refine (hu.applyLog p.withinKeys sep).save ?_
  change ∀ x ∈ u.keys, x ∉ (fuse l r).1.keys
  simpa only [keys,eq,List.map_append] using sep

end Shelf
end RAMLib.Sequence

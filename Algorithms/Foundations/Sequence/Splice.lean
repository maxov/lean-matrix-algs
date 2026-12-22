module
public import Algorithms.Foundations.Sequence.Boundary

/-! Split an indexed sequence before a given payload. Attach a second,
disjoint sequence immediately before that payload. A single shared
table retains the detached prefix and every unaffected sequence. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

namespace Shelf
open Rope
variable [DecidableEq α] {s : Shelf α} {r z : Rope α} {w : ℕ}

def splice (s : Shelf α) (w : ℕ) (x : α) (z : Rope α) : Shelf α × Rope α :=
  let (a,i) := s.fetch w x
  let (b,c) := s.split a i
  b.join z c.right

theorem splice_parts {xs ys : List (α × ℝ)} {x : α} {d : ℝ}
    (hr : s.Holds r) (hz : s.Holds z) (eq : r.items = xs ++ (x,d)::ys)
    (nd : (z.keys ++ r.keys).Nodup) (fit : r.items.length < 2^w)
    (size : (z.items ++ (x,d)::ys).length < 2^w) :
    let (a,t) := s.splice w x z
    t.items = z.items ++ (x,d)::ys ∧ a.Holds t ∧
    ((r.chop xs.length).left.items = xs ∧ a.Holds (r.chop xs.length).left) ∧ s.Keeps a (z.keys ++ r.keys) := by
  obtain ⟨zn,rn,sep⟩ := List.nodup_append.mp nd
  unfold splice
  rw [hr.fetch_at eq fit]
  have split := split_spec hr rn eq rfl fit
  let c := r.chop xs.length
  obtain ⟨el,er,hl,hc,keep⟩ := split
  have zk := keep hz (fun u hu m => sep u hu u m rfl)
  have k : r.keys = c.left.keys ++ c.right.keys := by simp [c,keys,el,er,eq]
  rw [k,List.nodup_append] at rn
  rw [k] at sep
  have nj : (z.keys ++ c.right.keys).Nodup := List.nodup_append.mpr
    ⟨zn,rn.2.1,fun u m v n => sep u m v (List.mem_append_right _ n)⟩
  obtain ⟨ej,hj,keep'⟩ := join_spec zk hc nj (w := w) (by rwa [er])
  refine ⟨ej.trans (by rw [er]),hj,⟨el,keep' hl ?_⟩,?_⟩
  · intro u hu m
    rcases List.mem_append.mp m with a|a
    · exact sep u a u (List.mem_append_left _ hu) rfl
    exact rn.2.2 u hu u a rfl
  · intro o ho avoid
    refine keep' (keep ho fun u m n => avoid u m (List.mem_append_right _ n)) ?_
    intro u m n
    apply avoid u m
    rw [k]
    rcases List.mem_append.mp n with a|a
    · exact List.mem_append_left _ a
    exact List.mem_append_right _ (List.mem_append_right _ a)

theorem splice_spec {xs ys : List (α × ℝ)} {x : α} {d : ℝ}
    (hr : s.Holds r) (hz : s.Holds z) (eq : r.items = xs ++ (x,d)::ys)
    (nd : (z.keys ++ r.keys).Nodup) (fit : r.items.length < 2^w)
    (size : (z.items ++ (x,d)::ys).length < 2^w) :
    let (a,t) := s.splice w x z
    t.items = z.items ++ (x,d)::ys ∧ a.Holds t ∧
    (∃ l, l.items = xs ∧ a.Holds l) ∧ s.Keeps a (z.keys ++ r.keys) := by
  obtain ⟨e,h,l,k⟩ := splice_parts hr hz eq nd fit size
  exact ⟨e,h,⟨_,l⟩,k⟩

end Shelf
end RAMLib.Sequence

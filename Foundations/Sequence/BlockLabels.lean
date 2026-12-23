module
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Data.Finset.Card

/-! Represent a partition by one indexed write per element. The head
of a leaf list names all its elements. Empty leaves emit no writes.
Disjoint children can concatenate their logs without renumbering. -/
@[expose] public section
namespace RAMLib.Sequence
open Finset
variable {α : Type*} [DecidableEq α]

structure BlockLabels (α : Type*) where
  name : α → α
  groups : List (α × List α)

namespace BlockLabels
variable {l r : BlockLabels α} {A B : Finset α}

def entries (g : α × List α) := (g.1 :: g.2).map fun x => (x,g.1)

def writes (l : BlockLabels α) := l.groups.flatMap entries

def leaf (xs : List α) : BlockLabels α :=
  ⟨fun x => xs.headD x,match xs with
    | [] => []
    | a::as => [(a,as)]⟩

def join (B : Finset α) (l r : BlockLabels α) : BlockLabels α :=
  ⟨fun x => if x ∈ B then l.name x else r.name x,l.groups ++ r.groups⟩

@[simp] theorem writes_join :
    (join B l r).writes = l.writes ++ r.writes := List.flatMap_append

omit [DecidableEq α] in
@[simp] theorem writes_leaf (xs : List α) :
    (leaf xs).writes = xs.map (fun x => (x,xs.headD x)) := by
  cases xs <;> simp [leaf,writes,entries]

structure Covers (l : BlockLabels α) (A : Finset α) : Prop where
  keys : (l.writes.map Prod.fst).Perm A.toList
  inside : ∀ x ∈ A, l.name x ∈ A
  value : ∀ z ∈ l.writes, z.2 = l.name z.1

omit [DecidableEq α] in
theorem leaf_covers {xs : List α} (order : xs.Perm A.toList) : (leaf xs).Covers A := by
  refine ⟨by simpa [Function.comp_def] using order,?_,?_⟩
  · intro x hx
    rw [← mem_toList,← order.mem_iff]
    cases xs with
    | nil => simp [← mem_toList,← order.mem_iff] at hx
    | cons y ys => exact List.mem_cons_self
  intro z hz
  rw [writes_leaf] at hz
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
  rfl

omit [DecidableEq α] in
theorem leaf_eq {xs : List α} {x y : α} (hx : x ∈ xs) :
    (leaf xs).name x = (leaf xs).name y := by
  cases xs
  · simp at hx
  rfl

omit [DecidableEq α] in
theorem Covers.mem (h : l.Covers A) {z : α × α} (hz : z ∈ l.writes) : z.1 ∈ A :=
  mem_toList.mp (h.keys.mem_iff.mp (List.mem_map_of_mem hz))

omit [DecidableEq α] in
theorem Covers.length (h : l.Covers A) : l.writes.length = A.card := by
  simpa using h.keys.length_eq

theorem Covers.join (hl : l.Covers B) (hr : r.Covers (A \ B)) (sub : B ⊆ A) :
    (BlockLabels.join B l r).Covers A := by
  refine ⟨?_,?_,?_⟩
  · rw [writes_join,List.map_append]
    apply (hl.keys.append hr.keys).trans
    have nd : (B.toList ++ (A \ B).toList).Nodup := by
      rw [List.nodup_append]
      refine ⟨nodup_toList _,nodup_toList _,?_⟩
      simp only [mem_toList,mem_sdiff]
      grind
    apply (List.perm_ext_iff_of_nodup nd (nodup_toList _)).mpr
    intro x
    simp only [List.mem_append,mem_toList,mem_sdiff]
    exact ⟨fun h => h.elim (@sub x) And.left,fun h => or_iff_not_imp_left.mpr (fun k => ⟨h,k⟩)⟩
  · intro x hx
    by_cases m : x ∈ B
    · simpa [BlockLabels.join,m] using sub (hl.inside x m)
    simpa [BlockLabels.join,m] using (mem_sdiff.mp (hr.inside x (mem_sdiff.mpr ⟨hx,m⟩))).1
  intro z hz
  rw [writes_join] at hz
  rcases List.mem_append.mp hz with h|h
  · simp only [BlockLabels.join,hl.mem h,ite_true,hl.value z h]
  simp only [BlockLabels.join,(mem_sdiff.mp (hr.mem h)).2,ite_false,hr.value z h]

theorem Covers.join_eq (hl : l.Covers B) (hr : r.Covers (A \ B))
    {x y : α} (hx : x ∈ A) (hy : y ∈ A) :
    (BlockLabels.join B l r).name x = (BlockLabels.join B l r).name y ↔
      (x ∈ B ∧ y ∈ B ∧ l.name x = l.name y) ∨ (x ∉ B ∧ y ∉ B ∧ r.name x = r.name y) := by
  have ne (x y : α) (m : x ∈ B) (h : y ∈ A) (k : y ∉ B) : l.name x ≠ r.name y :=
    fun eq => (mem_sdiff.mp (hr.inside y (mem_sdiff.mpr ⟨h,k⟩))).2 (eq ▸ hl.inside x m)
  by_cases h : x ∈ B <;> by_cases k : y ∈ B <;> simp [BlockLabels.join,h,k]
  · exact ne x y h hy k
  exact (ne y x k hx h).symm

end BlockLabels
end RAMLib.Sequence

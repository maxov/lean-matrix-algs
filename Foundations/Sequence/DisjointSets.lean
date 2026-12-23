module
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log

/-! Union by size. A nonroot remembers its size at the time it was
linked. That size at least doubles along every parent edge, so a find
operation takes logarithmically many steps without path compression. -/
@[expose] public section
namespace RAMLib.Sequence
open Finset

structure DisjointSets (n : ℕ) where
  parent : Fin n → Fin n
  rep : Fin n → Fin n
  mass : Fin n → ℕ
  fixed : ∀ i, rep (rep i) = rep i
  up : ∀ i, rep (parent i) = rep i
  pos : ∀ i, 0 < mass i
  bound : ∀ i, mass i ≤ n
  exactSize : ∀ i, rep i = i → mass i = #{j | rep j = i}
  double : ∀ i, rep i ≠ i → mass i * 2 ≤ mass (parent i)

namespace DisjointSets
variable {n : ℕ} (d : DisjointSets n) {a b : Fin n}

def singletons (n : ℕ) : DisjointSets n where
  parent := id
  rep := id
  mass _ := 1
  fixed _ := rfl
  up _ := rfl
  pos _ := Nat.zero_lt_one
  bound i := Nat.succ_le_of_lt (Nat.zero_lt_of_lt i.isLt)
  exactSize i _ := by simp [Finset.filter_eq']
  double _ h := (h rfl).elim

def block (a : Fin n) := univ.filter fun j => d.rep j = a

@[simp] theorem mem_block {i : Fin n} : i ∈ d.block a ↔ d.rep i = a := by simp [block]

theorem combined (ha : d.rep a = a) (hb : d.rep b = b) (ne : a ≠ b) :
    (d.block a ∪ d.block b).card = d.mass a + d.mass b := by
  have apart : Disjoint (d.block a) (d.block b) := disjoint_left.mpr fun _ h g =>
    ne ((d.mem_block.mp h).symm.trans (d.mem_block.mp g))
  rw [card_union_of_disjoint apart,d.exactSize _ ha,d.exactSize _ hb]
  rfl

theorem sum_le (ha : d.rep a = a) (hb : d.rep b = b) (ne : a ≠ b) :
    d.mass a + d.mass b ≤ n := by
  rw [← d.combined ha hb ne]
  simpa using (d.block a ∪ d.block b).card_le_univ

def remaining (i : Fin n) := Nat.log 2 n - Nat.log 2 (d.mass i)

theorem decrease (i : Fin n) (h : d.rep i ≠ i) :
    d.remaining (d.parent i) < d.remaining i := by
  have inc := Nat.log_mono_right (b := 2) (d.double i h)
  rw [Nat.log_mul_base (by decide) (d.pos i).ne'] at inc
  have cap := Nat.log_mono_right (b := 2) (d.bound (d.parent i))
  unfold remaining
  omega

/-- Attach the smaller root to the larger root. -/
def link (ha : d.rep a = a) (hb : d.rep b = b) (ne : a ≠ b)
    (small : d.mass a ≤ d.mass b) : DisjointSets n where
  parent := Function.update d.parent a b
  rep i := if d.rep i = a then b else d.rep i
  mass := Function.update d.mass b (d.mass a + d.mass b)
  fixed i := by
    by_cases h : d.rep i = a <;> simp [h,hb,ne.symm,d.fixed]
  up i := by
    by_cases h : i = a
    · subst i; simp [ha,hb,ne.symm]
    simp [Function.update_of_ne h,d.up]
  pos i := by
    rw [Function.update_apply]
    split
    · exact Nat.add_pos_left (d.pos a) _
    exact d.pos i
  bound i := by
    rw [Function.update_apply]
    split
    · exact d.sum_le ha hb ne
    exact d.bound i
  exactSize i hi := by
    by_cases eq : i = b
    · subst i
      rw [Function.update_self,← d.combined ha hb ne]
      congr 1
      ext j
      simp only [mem_union,mem_block,mem_filter,mem_univ,true_and]
      split <;> simp_all
    have old : d.rep i = i := by split at hi <;> grind
    have diff : i ≠ a := by rintro rfl; simp [ha,ne.symm] at hi
    rw [Function.update_of_ne eq,d.exactSize _ old]
    congr 1
    ext j
    simp only [mem_filter,mem_univ,true_and]
    split <;> grind
  double i hi := by
    by_cases eq : i = a
    · subst i
      rw [Function.update_of_ne ne,Function.update_self,Function.update_self]
      omega
    have old : d.rep i ≠ i := by
      intro h
      simp [h,eq] at hi
    have diff : i ≠ b := by rintro rfl; exact old hb
    rw [Function.update_of_ne diff,Function.update_of_ne eq,Function.update_apply]
    have h := d.double i old
    split
    · rename_i e; rw [e] at h; omega
    exact h

/-- The two boundary cases of a union are distinguished by the caller
when it needs to report a redundant edge or the final merge. -/
def union (i j : Fin n) : DisjointSets n :=
  if h : d.rep i = d.rep j then d
  else if le : d.mass (d.rep i) ≤ d.mass (d.rep j) then
    d.link (d.fixed i) (d.fixed j) h le
  else d.link (d.fixed j) (d.fixed i) (Ne.symm h) (Nat.le_of_not_ge le)

theorem union_eq (i j x y : Fin n) :
    (d.union i j).rep x = (d.union i j).rep y ↔
      d.rep x = d.rep y ∨ (d.rep x = d.rep i ∧ d.rep y = d.rep j) ∨
        (d.rep x = d.rep j ∧ d.rep y = d.rep i) := by
  unfold union
  split
  · grind
  split <;> simp only [link] <;> grind

end DisjointSets
end RAMLib.Sequence

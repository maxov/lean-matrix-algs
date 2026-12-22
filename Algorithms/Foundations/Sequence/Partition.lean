module
public import Algorithms.Foundations.Sequence.Table

/-! A split step singles out a child, a position within it, and
the two surrounding sequences. Both sides may be empty. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

open Rope

structure Partition (α : Type) (h : ℕ) where
  left : Rope α
  child : Tree α h
  right : Rope α
  index : ℕ

def Branch.partition (i : ℕ) : Branch α h → Partition α h
  | .two a b =>
    if i ≤ a.count then ⟨.empty,a,pack b,i⟩
    else ⟨pack a,b,.empty,i-a.count⟩
  | .three a b c =>
    if i ≤ a.count then ⟨.empty,a,pack (.two b c),i⟩
    else if i-a.count ≤ b.count then ⟨pack a,b,pack c,i-a.count⟩
    else ⟨pack (.two a b),c,.empty,i-a.count-b.count⟩

variable {i b : ℕ}

def Partition.finish (z : Partition α h) :=
  (z.child.divide z.index).rebuild z.left z.right

theorem Tree.partition (t : Tree α (h+1)) (i : ℕ) :
    t.divide i = (t.children.partition i).finish := by
  rw [Tree.divide]
  cases t.children with
  | two a b => simp only [Branch.partition]; split <;> rfl
  | three a b c =>
    have eq : i-a.count ≤ b.count ↔ i ≤ a.count+b.count := by omega
    simp only [Branch.partition,eq,Nat.sub_sub]
    split
    · rfl
    split <;> rfl

def Partition.keys (z : Partition α h) :=
  z.left.keys ++ (z.child.keys ++ z.right.keys)

theorem Branch.partition_keys (r : Branch α h) (i : ℕ) :
    (r.partition i).keys = r.items.map Prod.fst := by
  cases r <;> simp only [partition] <;> split
  all_goals try split
  all_goals simp [Partition.keys,Branch.items,Rope.keys,Tree.keys]

theorem Tree.partition_keys (t : Tree α (h+1)) (i : ℕ) :
    (t.children.partition i).keys = t.keys := by
  rw [Branch.partition_keys,children_items]; rfl

theorem Branch.partition_bound (r : Branch α h) (pos : i ≤ r.items.length) :
    (r.partition i).index ≤ (r.partition i).child.items.length := by
  cases r <;> simp only [partition,Branch.items,List.length_append,Tree.length] at pos ⊢
  all_goals split
  all_goals try split
  all_goals simp; omega

theorem Tree.divide_keys (x : Tree α h) (pos : i ≤ x.items.length)
    (len : x.items.length < 2^b) :
    (x.divide i).left.keys ++ (x.divide i).right.keys = x.keys := by
  rw [Rope.keys,Rope.keys,← List.map_append,(x.divide_spec i pos len).same]; rfl

end RAMLib.Sequence

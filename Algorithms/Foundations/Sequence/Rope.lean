module
public import Algorithms.Foundations.Sequence.Join

/-! The empty sequence, measured concatenation and cached minimum.
A split can be rebuilt from its two siblings at each tree level. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

inductive Rope (α : Type)
  | empty
  | full (tree : Chunk α)

namespace Rope

def pack (t : Tree α h) : Rope α := .full ⟨h,t⟩

def items : Rope α → List (α × ℝ)
  | .empty => []
  | .full t => t.items

def count : Rope α → ℕ
  | .empty => 0
  | .full t => t.tree.count

def shift (d : ℝ) : Rope α → Rope α
  | .empty => .empty
  | .full t => pack (t.tree.shift d)

def minimum? : Rope α → Option (α × ℝ)
  | .empty => none
  | .full t => some t.tree.best

def cat : Rope α → Rope α → Rope α × ℕ
  | .empty,r => (r,1)
  | l,.empty => (l,1)
  | .full l,.full r => let (t,n) := join l r; (.full t,n)

@[simp] theorem items_empty : (empty : Rope α).items = [] := rfl
@[simp] theorem items_pack (t : Tree α h) : (pack t).items = t.items := rfl

@[simp] theorem length (r : Rope α) : r.items.length = r.count := by
  cases r with
  | empty => rfl
  | full a => exact a.tree.length

@[simp] theorem shift_items (r : Rope α) (d : ℝ) :
    (r.shift d).items = r.items.map (offset d) := by
  cases r with
  | empty => rfl
  | full t => exact t.tree.shift_items d

theorem minimum_spec (r : Rope α) :
    match r.minimum? with
    | none => r.items = []
    | some x => Minimum x r.items := by
  cases r with
  | empty => rfl
  | full t => exact t.tree.minimum

@[simp] theorem cat_items (a b : Rope α) : (cat a b).1.items = a.items ++ b.items := by
  cases a with
  | empty => rfl
  | full a => cases b with
    | empty => exact (List.append_nil _).symm
    | full b => exact (join_spec a b).1

theorem height_lt (t : Tree α h) {w : ℕ} (fit : t.items.length < 2^w) : h < w := by
  by_contra! big
  exact (Nat.pow_le_pow_right (by decide) big).not_gt (t.leaves.trans_lt fit)

theorem cat_cost (a b : Rope α) {w : ℕ} (fit : (a.items ++ b.items).length < 2^w) :
    (cat a b).2 ≤ w+2 := by
  cases a with
  | empty => exact Nat.le_add_left _ _ |>.trans' (by decide : 1 ≤ 2)
  | full a => cases b with
    | empty => exact Nat.le_add_left _ _ |>.trans' (by decide : 1 ≤ 2)
    | full b =>
      rw [List.length_append] at fit
      have l : a.height < w := height_lt a.tree ((Nat.le_add_right _ _).trans_lt fit)
      have r : b.height < w := height_lt b.tree ((Nat.le_add_left _ _).trans_lt fit)
      exact (join_spec a b).2.trans (by omega)

end Rope

structure Split (α : Type) where
  left : Rope α
  right : Rope α
  visits : ℕ

namespace Split

def rebuild (z : Split α) (l r : Rope α) : Split α :=
  let (a,x) := l.cat z.left
  let (b,y) := z.right.cat r
  ⟨a,b,z.visits+x+y+1⟩

structure At (z : Split α) (xs : List (α × ℝ)) (i bound : ℕ) : Prop where
  same : z.left.items ++ z.right.items = xs
  pos : z.left.items.length = i
  work : z.visits ≤ bound

def levelCost (w : ℕ) := 2*(w+2)+1

theorem At.rebuild {z : Split α} {xs : List (α × ℝ)} {i n w : ℕ}
    (h : z.At xs i n) (l r : Rope α) (fit : (l.items ++ xs ++ r.items).length < 2^w) :
    (z.rebuild l r).At (l.items ++ xs ++ r.items) (l.items.length+i) (n+levelCost w) := by
  have eq := h.same
  rw [← eq] at fit
  simp only [List.length_append] at fit
  have a := l.cat_cost z.left (w := w) (by rw [List.length_append]; omega)
  have b := z.right.cat_cost r (w := w) (by rw [List.length_append]; omega)
  constructor
  · simp only [Split.rebuild,Rope.cat_items,← eq,List.append_assoc]
  · simp only [Split.rebuild,Rope.cat_items,List.length_append,h.pos]
  · simp only [Split.rebuild,levelCost]
    have := h.work
    omega

end Split
end RAMLib.Sequence

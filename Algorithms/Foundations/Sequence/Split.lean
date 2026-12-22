module
public import Algorithms.Foundations.Sequence.Rope

/-! Split before position i. Follow one child at each level, using
cached lengths. Reassemble the two sides as balanced trees. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}
open Rope Split

def Tree.divide : {n : ℕ} → Tree α n → ℕ → Split α
  | 0,t,i => if i = 0 then ⟨.empty,pack t,1⟩ else ⟨pack t,.empty,1⟩
  | _+1,t,i => match t.children with
    | .two a b =>
      if i ≤ a.count then (a.divide i).rebuild .empty (pack b)
      else (b.divide (i-a.count)).rebuild (pack a) .empty
    | .three a b c =>
      if i ≤ a.count then (a.divide i).rebuild .empty (pack (.two b c))
      else if i ≤ a.count+b.count then
        (b.divide (i-a.count)).rebuild (pack a) (pack c)
      else (c.divide (i-(a.count+b.count))).rebuild (pack (.two a b)) .empty

theorem Tree.divide_spec (t : Tree α h) (i : ℕ) (pos : i ≤ t.items.length)
    {w : ℕ} (fit : t.items.length < 2^w) :
    (t.divide i).At t.items i (1+h*levelCost w) := by
  induction h generalizing i with
  | zero =>
    have sz : t.items.length = 1 := by
      obtain ⟨t,ok⟩ := t
      cases t; rfl
    rw [divide]
    split
    next eq => exact ⟨rfl,eq.symm,by simp⟩
    next ne => exact ⟨(List.append_nil _),sz.trans (by omega),by simp⟩
  | succ h ih =>
    rw [divide]
    rw [← t.children_items] at fit pos ⊢
    rw [Nat.succ_mul,← Nat.add_assoc]
    generalize t.children = branch at fit pos ⊢
    cases branch with
    | two a b =>
      simp only [Branch.items,List.length_append] at fit pos ⊢
      have := a.length
      split
      next le =>
        have z := (ih a i (by omega) (by omega)).rebuild (w := w) .empty (pack b)
          (by simp only [items_empty,items_pack,List.nil_append,List.length_append]; exact fit)
        simpa only [items_empty,items_pack,List.nil_append,List.length_nil,Nat.zero_add] using z
      next gt =>
        have z := (ih b (i-a.count) (by omega) (by omega)).rebuild (w := w) (pack a) .empty
          (by simp only [items_empty,items_pack,List.append_nil,List.length_append]; exact fit)
        simpa only [items_empty,items_pack,List.append_nil,
          show a.items.length+(i-a.count) = i by omega] using z
    | three a b c =>
      simp only [Branch.items,List.length_append] at fit pos ⊢
      have := a.length
      have := b.length
      split
      next le =>
        have z := (ih a i (by omega) (by omega)).rebuild (w := w) .empty (pack (.two b c))
          (by simp only [items_empty,items_pack,List.nil_append,two_items,List.length_append]; exact fit)
        simpa only [items_empty,items_pack,List.nil_append,two_items,List.length_nil,Nat.zero_add] using z
      next gt =>
        split
        next le =>
          have z := (ih b (i-a.count) (by omega) (by omega)).rebuild (w := w) (pack a) (pack c)
            (by simp only [items_pack,List.length_append]; omega)
          simpa only [items_pack,List.append_assoc,show a.items.length+(i-a.count) = i by omega] using z
        next large =>
          have z := (ih c (i-(a.count+b.count)) (by omega) (by omega)).rebuild (w := w)
            (pack (.two a b)) .empty
            (by simp only [items_pack,items_empty,two_items,List.append_nil,List.length_append]; omega)
          simpa only [items_pack,items_empty,two_items,List.append_nil,List.length_append,
            List.append_assoc,show a.items.length+b.items.length+(i-(a.count+b.count)) = i by omega]
            using z

def Rope.divide (r : Rope α) (i : ℕ) : Split α := match r with
  | .empty => ⟨.empty,.empty,1⟩
  | .full t => t.tree.divide i

def splitCost (w : ℕ) := 1+w*levelCost w

theorem Rope.divide_spec (r : Rope α) (i : ℕ) (pos : i ≤ r.items.length)
    {w : ℕ} (fit : r.items.length < 2^w) : (r.divide i).At r.items i (splitCost w) := by
  cases r with
  | empty => exact ⟨rfl,(Nat.eq_zero_of_le_zero pos).symm,Nat.le_add_right 1 _⟩
  | full t =>
    have h := t.tree.divide_spec i pos fit
    exact ⟨h.same,h.pos,h.work.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (height_lt t.tree fit).le) _)⟩

theorem Rope.cut_at (r : Rope α) {xs ys : List (α × ℝ)} {i w : ℕ}
    (eq : r.items = xs ++ ys) (atPos : i = xs.length) (fit : r.items.length < 2^w) :
    let z := r.divide i
    z.left.items = xs ∧ z.right.items = ys ∧ z.visits ≤ splitCost w := by
  have hx := r.divide_spec i (by rw [eq,List.length_append,atPos]; omega) fit
  have h := List.append_inj (hx.same.trans eq) (hx.pos.trans atPos)
  exact ⟨h.1,h.2,hx.work⟩

end RAMLib.Sequence

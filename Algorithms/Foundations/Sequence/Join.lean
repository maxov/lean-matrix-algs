module
public import Algorithms.Foundations.Sequence.Tree

/-! Concatenate two nonempty sequences. Descend the boundary spine of
the taller tree until heights match. An overflow carries two subtrees
of equal height up one level. Each visited level touches one branch
and at most three child roots. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

inductive Branch (α : Type) (h : ℕ)
  | two (a b : Tree α h)
  | three (a b c : Tree α h)

def Branch.items : Branch α h → List (α × ℝ)
  | .two a b => a.items ++ b.items
  | .three a b c => a.items ++ (b.items ++ c.items)

def Tree.children (t : Tree α (h+1)) : Branch α h :=
  match t with
  | ⟨.two _ _ d a b,g⟩ =>
    .two (Tree.shift d ⟨a,g.1⟩) (Tree.shift d ⟨b,g.2.1⟩)
  | ⟨.three _ _ d a b c,g⟩ =>
    .three (Tree.shift d ⟨a,g.1⟩) (Tree.shift d ⟨b,g.2.1⟩) (Tree.shift d ⟨c,g.2.2.1⟩)

@[simp] theorem Tree.children_items (t : Tree α (h+1)) : t.children.items = t.items := by
  obtain ⟨t,ok⟩ := t
  cases t <;> simp [children,Branch.items,shift,Raw.shift_items,items,Raw.items]

inductive Carry (α : Type) (h : ℕ)
  | one (a : Tree α h)
  | pair (a b : Tree α h)

namespace Carry

def items : Carry α h → List (α × ℝ)
  | .one a => a.items
  | .pair a b => a.items ++ b.items

def pushLeft (b : Tree α h) : Carry α h → Carry α (h+1)
  | .one x => .one (.two x b)
  | .pair x y => .one (.three x y b)

def pushRight (a : Tree α h) : Carry α h → Carry α (h+1)
  | .one x => .one (.two a x)
  | .pair x y => .one (.three a x y)

def pushLeft₂ (b c : Tree α h) : Carry α h → Carry α (h+1)
  | .one x => .one (.three x b c)
  | .pair x y => .pair (.two x y) (.two b c)

def pushRight₂ (a b : Tree α h) : Carry α h → Carry α (h+1)
  | .one x => .one (.three a b x)
  | .pair x y => .pair (.two a b) (.two x y)

@[simp] theorem pushLeft_items (u : Carry α h) (b : Tree α h) :
    (u.pushLeft b).items = u.items ++ b.items := by cases u <;> simp [pushLeft,items]

@[simp] theorem pushRight_items (u : Carry α h) (a : Tree α h) :
    (u.pushRight a).items = a.items ++ u.items := by cases u <;> simp [pushRight,items]

@[simp] theorem pushLeft₂_items (u : Carry α h) (b c : Tree α h) :
    (u.pushLeft₂ b c).items = u.items ++ (b.items ++ c.items) := by
  cases u <;> simp [pushLeft₂,items]

@[simp] theorem pushRight₂_items (u : Carry α h) (a b : Tree α h) :
    (u.pushRight₂ a b).items = a.items ++ (b.items ++ u.items) := by
  cases u <;> simp [pushRight₂,items]

end Carry

def prepend (x : Tree α k) : (d : ℕ) → Tree α (k+d) → Carry α (k+d) × ℕ
  | 0,t => (.pair x t,1)
  | d+1,t => match t.children with
    | .two a b =>
      let (u,n) := prepend x d a
      (u.pushLeft b,n+1)
    | .three a b c =>
      let (u,n) := prepend x d a
      (u.pushLeft₂ b c,n+1)

def append (x : Tree α k) : (d : ℕ) → Tree α (k+d) → Carry α (k+d) × ℕ
  | 0,t => (.pair t x,1)
  | d+1,t => match t.children with
    | .two a b =>
      let (u,n) := append x d b
      (u.pushRight a,n+1)
    | .three a b c =>
      let (u,n) := append x d c
      (u.pushRight₂ a b,n+1)

theorem prepend_spec (x : Tree α k) (d : ℕ) (t : Tree α (k+d)) :
    (prepend x d t).1.items = x.items ++ t.items ∧ (prepend x d t).2 = d+1 := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [prepend,← t.children_items]
    cases t.children <;> simp [Branch.items,(ih _).1,(ih _).2]

theorem append_spec (x : Tree α k) (d : ℕ) (t : Tree α (k+d)) :
    (append x d t).1.items = t.items ++ x.items ∧ (append x d t).2 = d+1 := by
  induction d with
  | zero => exact ⟨rfl,rfl⟩
  | succ d ih =>
    rw [append,← t.children_items]
    cases t.children <;> simp [Branch.items,(ih _).1,(ih _).2]


structure Chunk (α : Type) where
  height : ℕ
  tree : Tree α height

def Chunk.items (t : Chunk α) := t.tree.items

def Carry.finish : Carry α h → Chunk α
  | .one x => ⟨h,x⟩
  | .pair x y => ⟨h+1,.two x y⟩

@[simp] theorem Carry.finish_items (u : Carry α h) : u.finish.items = u.items := by
  cases u <;> simp [finish,Chunk.items,items]

def Tree.resize (x : Tree α h) (eq : h = k) : Tree α k := eq ▸ x

@[simp] theorem Tree.resize_items (x : Tree α h) (eq : h = k) :
    (x.resize eq).items = x.items := by subst k; rfl

def join (a b : Chunk α) : Chunk α × ℕ :=
  if e : a.height ≤ b.height then
    let d := b.height - a.height
    let (u,n) := prepend a.tree d (b.tree.resize (by unfold d; omega))
    (u.finish,n+1)
  else
    let d := a.height - b.height
    let (u,n) := append b.tree d (a.tree.resize (by unfold d; omega))
    (u.finish,n+1)

theorem join_spec (a b : Chunk α) :
    (join a b).1.items = a.items ++ b.items ∧
    (join a b).2 ≤ max a.height b.height + 2 := by
  unfold join
  split
  · dsimp only
    rw [Carry.finish_items,(prepend_spec ..).1,(prepend_spec ..).2,Tree.resize_items]
    exact ⟨rfl,by omega⟩
  dsimp only
  rw [Carry.finish_items,(append_spec ..).1,(append_spec ..).2,Tree.resize_items]
  exact ⟨rfl,by omega⟩

end RAMLib.Sequence

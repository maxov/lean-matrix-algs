module
public import Algorithms.Structures.Sequence.Spine

/-! On the way down, continue with one end child and stack the
others. On the way up, join the two groups in their original order. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

inductive Side | left | right

def focus : Side → Branch α h → Tree α h
  | .left,.two x _ | .left,.three x _ _ => x
  | .right,.two _ y | .right,.three _ _ y => y

def siblings : Side → Branch α h → Carry α h
  | .left,.two _ y | .right,.two y _ => .one y
  | .left,.three _ y z | .right,.three y z _ => .pair y z

def ordered {β : Type} (side : Side) (x y : β) :=
  match side with
  | .left => (x,y)
  | .right => (y,x)

def combine : Carry α h → Carry α h → Carry α (h+1)
  | .one x,.one y => .one (.two x y)
  | .one x,.pair y z => .one (.three x y z)
  | .pair x y,.one z => .one (.three x y z)
  | .pair x y,.pair z t => .pair (.two x y) (.two z t)

def rebuild (side : Side) (a b : Carry α h) :=
  let (l,r) := ordered side a b
  combine l r

def start (side : Side) (x y : Tree α h) :=
  let (l,r) := ordered side x y
  Carry.pair l r

def descend {k : ℕ} (side : Side) (x : Tree α k) :
    (d : ℕ) → Tree α (k+d) → Carry α (k+d)
  | 0,t => start side x t
  | d+1,t => rebuild side (descend side x d (focus side t.children)) (siblings side t.children)

theorem descend_left {k : ℕ} (x : Tree α k) (d : ℕ) (t : Tree α (k+d)) :
    descend .left x d t = (prepend x d t).1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [descend,prepend,ih]
    cases t.children with
    | two l r => simp only [focus]; cases (prepend x d l).1 <;> rfl
    | three l m r => simp only [focus]; cases (prepend x d l).1 <;> rfl

theorem descend_right {k : ℕ} (x : Tree α k) (d : ℕ) (t : Tree α (k+d)) :
    descend .right x d t = (RAMLib.Sequence.append x d t).1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [descend,RAMLib.Sequence.append,ih]
    cases t.children with
    | two l r => simp only [focus]; cases (RAMLib.Sequence.append x d r).1 <;> rfl
    | three l m r => simp only [focus]; cases (RAMLib.Sequence.append x d r).1 <;> rfl

def groupKeys (u : Carry α h) := u.items.map Prod.fst

def first (a : Layout α) : Carry α h → ℕ
  | .one x | .pair x _ => address a x

def second (a : Layout α) : Carry α h → ℕ
  | .one _ => 0
  | .pair _ y => address a y

def Group (a : Layout α) (g : Guide α) (s : State) : Carry α h → Prop
  | .one x => Holds a g s x
  | .pair x y => Holds a g s x ∧ Holds a g s y

theorem combine_items (l r : Carry α h) : (combine l r).items = l.items++r.items := by
  cases l <;> cases r <;> simp [combine,Carry.items]

@[simp] theorem group_one (x : Tree α h) : groupKeys (.one x) = x.keys := rfl
@[simp] theorem group_pair (x y : Tree α h) :
    groupKeys (.pair x y) = x.keys++y.keys := List.map_append ..

theorem group_combine (l r : Carry α h) :
    groupKeys (combine l r) = groupKeys l ++ groupKeys r := by simp [groupKeys,combine_items]

theorem group_fit (ar : Arena w b a) (ht : h < b) (r : Carry α h) :
    0 < first a r ∧ first a r < 2^w ∧ second a r < 2^w := by
  cases r with
  | one x => exact ⟨(address_fit ar ht x).1,(address_fit ar ht x).2,Nat.two_pow_pos w⟩
  | pair x y => exact ⟨(address_fit ar ht x).1,(address_fit ar ht x).2,(address_fit ar ht y).2⟩

end RAMLib.Algebraic.Spine

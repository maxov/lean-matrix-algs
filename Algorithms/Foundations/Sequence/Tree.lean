module
public import Algorithms.Foundations.Sequence.Minimum

/-! Nonempty balanced sequences with constant-time lazy range addition
and minimum. All children have the same height. The proof of validity
is erased. Only branch records, weights and payloads need storage. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

inductive Raw (α : Type) : ℕ → Type
  | leaf (x : α × ℝ) : Raw α 0
  | two {n : ℕ} (count : ℕ) (best : α × ℝ) (tag : ℝ) (a b : Raw α n) : Raw α (n+1)
  | three {n : ℕ} (count : ℕ) (best : α × ℝ) (tag : ℝ) (a b c : Raw α n) : Raw α (n+1)

namespace Raw

def count : Raw α h → ℕ
  | .leaf _ => 1
  | .two n .. | .three n .. => n

def best : Raw α h → α × ℝ
  | .leaf x | .two _ x .. | .three _ x .. => x

def items {h : ℕ} : Raw α h → List (α × ℝ)
  | .leaf x => [x]
  | .two _ _ d a b => (a.items ++ b.items).map (offset d)
  | .three _ _ d a b c => (a.items ++ (b.items ++ c.items)).map (offset d)

def sound (t : Raw α h) := t.items.length = t.count ∧ Minimum t.best t.items

def good {h : ℕ} : Raw α h → Prop
  | .leaf _ => True
  | .two n w d a b => a.good ∧ b.good ∧ (two n w d a b).sound
  | .three n w d a b c => a.good ∧ b.good ∧ c.good ∧ (three n w d a b c).sound

theorem good_sound {t : Raw α h} (ok : t.good) : t.sound := by
  cases t with
  | leaf x => exact ⟨rfl,.single x⟩
  | two => exact ok.2.2
  | three => exact ok.2.2.2

def shift (d : ℝ) : Raw α h → Raw α h
  | .leaf x => .leaf (offset d x)
  | .two n x r a b => .two n (offset d x) (r+d) a b
  | .three n x r a b c => .three n (offset d x) (r+d) a b c

theorem shift_items (t : Raw α h) (d : ℝ) :
    (t.shift d).items = t.items.map (offset d) := by
  cases t <;> simp [shift,items]

theorem shift_good {t : Raw α h} (ok : t.good) (d : ℝ) : (t.shift d).good := by
  have sz : (t.shift d).count = t.count := by cases t <;> rfl
  have win : (t.shift d).best = offset d t.best := by cases t <;> rfl
  have valid : (t.shift d).sound := by
    unfold sound
    rw [win,sz,shift_items,List.length_map]
    exact ⟨(good_sound ok).1,(good_sound ok).2.shift d⟩
  cases t with
  | leaf => trivial
  | two => exact ⟨ok.1,ok.2.1,valid⟩
  | three => exact ⟨ok.1,ok.2.1,ok.2.2.1,valid⟩

theorem leaves (t : Raw α h) : 2^h ≤ t.items.length := by
  induction t with
  | leaf => exact le_rfl
  | two _ _ _ _ _ ih jh =>
    simp only [items,List.length_map,List.length_append,Nat.pow_succ]
    omega
  | three _ _ _ _ _ _ ih jh kh =>
    simp only [items,List.length_map,List.length_append,Nat.pow_succ]
    omega

end Raw

def Tree (α : Type) (h : ℕ) := { t : Raw α h // t.good }

namespace Tree

def items (t : Tree α h) := t.val.items
def count (t : Tree α h) := t.val.count
def best (t : Tree α h) := t.val.best

theorem length (t : Tree α h) : t.items.length = t.count := (Raw.good_sound t.property).1
theorem minimum (t : Tree α h) : Minimum t.best t.items := (Raw.good_sound t.property).2
theorem leaves (t : Tree α h) : 2^h ≤ t.items.length := t.val.leaves

def shift (d : ℝ) (t : Tree α h) : Tree α h := ⟨t.val.shift d,Raw.shift_good t.property d⟩
def leaf (x : α × ℝ) : Tree α 0 := ⟨.leaf x,trivial⟩

def two (a b : Tree α h) : Tree α (h+1) :=
  ⟨.two (a.count+b.count) (lower a.best b.best) 0 a.val b.val,by
    refine ⟨a.property,b.property,?_⟩
    simp only [Raw.sound,Raw.items,offset_zero,List.map_id,Raw.count,Raw.best,List.length_append]
    exact ⟨congrArg₂ Nat.add a.length b.length,a.minimum.append b.minimum⟩⟩

def three (a b c : Tree α h) : Tree α (h+1) :=
  ⟨.three (a.count+(b.count+c.count)) (lower a.best (lower b.best c.best)) 0 a.val b.val c.val,by
    refine ⟨a.property,b.property,c.property,?_⟩
    simp only [Raw.sound,Raw.items,offset_zero,List.map_id,Raw.count,Raw.best,List.length_append]
    exact ⟨congrArg₂ Nat.add a.length (congrArg₂ Nat.add b.length c.length),
      a.minimum.append (b.minimum.append c.minimum)⟩⟩

@[simp] theorem leaf_items (x : α × ℝ) : (leaf x).items = [x] := rfl

@[simp] theorem shift_items (t : Tree α h) (d : ℝ) :
    (t.shift d).items = t.items.map (offset d) := t.val.shift_items d

@[simp] theorem two_items (a b : Tree α h) :
    (two a b).items = a.items ++ b.items := by simp [items,two,Raw.items]

@[simp] theorem three_items (a b c : Tree α h) :
    (three a b c).items = a.items ++ (b.items ++ c.items) := by simp [items,three,Raw.items]

end Tree
end RAMLib.Sequence

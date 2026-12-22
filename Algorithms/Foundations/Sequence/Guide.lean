module
public import Algorithms.Foundations.Sequence.Split

/-! Locate a leaf by its payload. A node's address is its height and
the payload of its cached minimum. Its parent entry stores a key one
level higher and the number of leaves in preceding siblings. No
internal pointer changes under lazy shifts. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

abbrev Guide (α : Type) := ℕ → α → Option (α × ℕ)

namespace Tree

def keys (t : Tree α h) := t.items.map Prod.fst
def key (t : Tree α h) := t.best.1

theorem key_mem (t : Tree α h) : t.key ∈ t.keys := List.mem_map_of_mem t.minimum.mem

@[simp] theorem key_shift (t : Tree α h) (d : ℝ) : (t.shift d).key = t.key := by
  obtain ⟨t,ok⟩ := t
  cases t <;> rfl

@[simp] theorem keys_shift (t : Tree α h) (d : ℝ) : (t.shift d).keys = t.keys := by
  simp only [keys,shift_items,List.map_map]
  rfl

@[simp] theorem keys_length (t : Tree α h) : t.keys.length = t.count := by
  rw [keys,List.length_map,t.length]

@[simp] theorem count_shift (t : Tree α h) (d : ℝ) : (t.shift d).count = t.count := by
  rw [← keys_length,keys_shift,keys_length]

end Tree

namespace Guide

def links (g : Guide α) : {n : ℕ} → Raw α n → Prop
  | 0,_ => True
  | n+1,.two _ w _ a b =>
    links g a ∧ links g b ∧
    g n a.best.1 = some (w.1,0) ∧ g n b.best.1 = some (w.1,a.count)
  | n+1,.three _ w _ a b c =>
    links g a ∧ links g b ∧ links g c ∧
    g n a.best.1 = some (w.1,0) ∧ g n b.best.1 = some (w.1,a.count) ∧
    g n c.best.1 = some (w.1,a.count+b.count)

def Inner (g : Guide α) (t : Tree α h) := links g t.val

variable {g : Guide α} {t : Tree α h}

@[simp] theorem inner_shift (g : Guide α) (t : Tree α h) (d : ℝ) :
    Inner g (t.shift d) ↔ Inner g t := by
  obtain ⟨t,ok⟩ := t
  cases t <;> rfl

def BranchOK (g : Guide α) (p : α) : Branch α h → Prop
  | .two a b =>
    Inner g a ∧ Inner g b ∧ g h a.key = some (p,0) ∧ g h b.key = some (p,a.count)
  | .three a b c =>
    Inner g a ∧ Inner g b ∧ Inner g c ∧ g h a.key = some (p,0) ∧
    g h b.key = some (p,a.count) ∧ g h c.key = some (p,a.count+b.count)

theorem children (g : Guide α) (t : Tree α (h+1)) :
    Inner g t ↔ BranchOK g t.key t.children := by
  obtain ⟨t,ok⟩ := t
  cases t <;> simp only [Tree.children,BranchOK,inner_shift,Tree.key_shift,Tree.count_shift] <;> rfl

structure Cursor (α : Type) where
  height : ℕ
  key : α
  index : ℕ

def Cursor.add (i : ℕ) (r : Cursor α) : Cursor α := { r with index := i+r.index }

def seek (g : Guide α) : ℕ → ℕ → α → Cursor α
  | 0,n,x => ⟨n,x,0⟩
  | f+1,n,x => match g n x with
    | none => ⟨n,x,0⟩
    | some (p,i) => (seek g f (n+1) p).add i

theorem step {x y p : α} {i j f : ℕ}
    (ih : seek g (h+1+f) 0 x = (seek g (1+f) h y).add i)
    (edge : g h y = some (p,j)) :
    seek g (h+1+f) 0 x = (seek g f (h+1) p).add (j+i) := by
  rw [ih,Nat.add_comm 1,seek,edge]
  simp [Cursor.add,← Nat.add_assoc,Nat.add_comm i j]


theorem split_index {a b : List α} {i : ℕ} {x : α} (eq : (a ++ b)[i]? = some x) :
    a[i]? = some x ∨ ∃ j, b[j]? = some x ∧ i = a.length+j := by
  by_cases lt : i < a.length
  · exact .inl ((List.getElem?_append_left lt).symm.trans eq)
  rw [List.getElem?_append_right (by omega)] at eq
  exact .inr ⟨_,eq,by omega⟩

theorem Inner.ascend (ok : Inner g t) {i : ℕ} {x : α} (atX : t.keys[i]? = some x) (f : ℕ) :
    seek g (h+f) 0 x = (seek g f h t.key).add i := by
  induction h generalizing i f with
  | zero =>
    obtain ⟨t,valid⟩ := t
    cases t with
    | leaf y =>
      change [y.1][i]? = some x at atX
      cases i <;> simp at atX
      subst x
      simp [Tree.key,Tree.best,Raw.best,Cursor.add]
  | succ h ih =>
    rw [children] at ok
    rw [Tree.keys,← t.children_items] at atX
    generalize t.key = p at ok ⊢
    generalize t.children = br at ok atX
    have up {z : Tree α h} (valid : Inner g z) {j k : ℕ} (loc : z.keys[j]? = some x)
        (edge : g h z.key = some (p,k)) :
        seek g (h+1+f) 0 x = (seek g f (h+1) p).add (k+j) :=
      step (by rw [Nat.add_assoc]; exact ih valid loc (1+f)) edge
    cases br with
    | two a b =>
      obtain ⟨ha,hb,ea,eb⟩ := ok
      simp only [Branch.items,List.map_append] at atX
      rcases split_index atX with left | ⟨j,right,rfl⟩
      · simpa using up ha left ea
      · rw [List.length_map,Tree.length]; exact up hb right eb
    | three a b c =>
      obtain ⟨ha,hb,hc,ea,eb,ec⟩ := ok
      simp only [Branch.items,List.map_append] at atX
      rcases split_index atX with left | ⟨j,tail,rfl⟩
      · simpa using up ha left ea
      rw [List.length_map,Tree.length]
      rcases split_index tail with mid | ⟨l,last,rfl⟩
      · exact up hb mid eb
      · rw [List.length_map,Tree.length,← Nat.add_assoc]; exact up hc last ec

def Root (g : Guide α) (t : Tree α h) := Inner g t ∧ g h t.key = none

theorem Root.locate (ok : Root g t) {i w : ℕ} {x : α}
    (atX : t.keys[i]? = some x) (fit : t.items.length < 2^w) :
    seek g w 0 x = ⟨h,t.key,i⟩ := by
  have := Rope.height_lt t fit
  obtain ⟨f,rfl⟩ : ∃ f, w = h+(f+1) := ⟨w-h-1,by omega⟩
  rw [ok.1.ascend atX,seek.eq_2 g h t.key f,ok.2]
  simp [Cursor.add]

end Guide
end RAMLib.Sequence

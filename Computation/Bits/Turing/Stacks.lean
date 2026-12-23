import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-! Simultaneous stack edits on CSLib work tapes. Each nonempty
stack occupies [-length, -1], with the head on its first symbol. -/
namespace BitComplexity.Stack
open Turing
noncomputable section

variable {k : ℕ} {α Q : Type}

def pos (l : List α) : ℤ := -(l.length : ℤ)

def cells : List α → ℤ → Option α
  | [] => fun _ => none
  | a::l => Function.update (cells l) (pos (a::l)) (some a)

theorem blank (l : List α) (i : ℤ) (h : i < pos l) : cells l i = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [cells,Function.update_of_ne h.ne]
    apply ih
    simp only [pos,List.length_cons,Nat.cast_add,Nat.cast_one] at *
    omega

@[simp] theorem read (l : List α) : cells l (pos l) = l.head? := by
  cases l <;> simp [cells]

inductive Edit (α : Type) where
  | keep
  | pop
  | push (x : α)

namespace Edit

inductive Changes : Edit α → List α → List α → Prop
  | keep (l) : Changes .keep l l
  | pop (x l) : Changes .pop (x::l) l
  | push (x l) : Changes (.push x) l (x::l)

def first : Edit α → Option (Option α) × SignType
  | .keep => (none,0)
  | .pop => (some none,1)
  | .push _ => (none,-1)

def pending : Edit α → Option α
  | .push x => some x
  | _ => none

theorem move {e : Edit α} {x y : List α} (h : e.Changes x y) :
    pos x + (e.first.2.cast : ℤ) = pos y := by
  cases h <;> simp [pos,first,SignType.cast]; omega

theorem write {e : Edit α} {x y : List α} (h : e.Changes x y) :
    (let t := match e.first.1 with
      | none => cells x
      | some v => Function.update (cells x) (pos x) v
     match e.pending with
      | none => t
      | some v => Function.update t (pos y) (some v)) = cells y := by
  cases h with
  | keep | push => rfl
  | pop a _ =>
    change Function.update (cells (a::y)) _ none = cells y
    rw [cells,Function.update_idem]
    have eq := blank y (pos (a::y)) (by simp [pos])
    exact Function.update_eq_self_iff.mpr eq.symm
end Edit

end
end BitComplexity.Stack

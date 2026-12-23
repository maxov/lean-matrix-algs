import Algorithms.Matrix.RowMajor.Array
import Applications.Cut.Nonuniform.Gram.Stage

/-! The original elimination attaches a pivot to the right of its
recursive result. Stacking blocks downwards preserves that ordering,
including the ordering of coordinates inside each block. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

abbrev Factor (n : ℕ) := Σ d : ℕ, Fin n → Fin d → ℚ

def attach (A : Fin n → Fin n → ℚ) (x : Fin n) (F : Factor n) : Factor n :=
  ⟨F.1+(vec (coeff A x)).1,fun y =>
    Fin.append (F.2 y) (fun u => A y x * (vec (coeff A x)).2 u)⟩

theorem attach_zero (h : A x x = 0) (F : Factor n) : attach A x F = F := by
  obtain ⟨d,v⟩ := F
  unfold attach coeff
  rw [h,inv_zero]
  change (⟨d+0,fun y => Fin.append (v y) (fun u : Fin 0 => A y x * (vec 0).2 u)⟩ : Factor n) = _
  congr 1
  funext y
  exact Fin.append_right_nil _ _ rfl

theorem residual_zero (h : A x x = 0) : residual A x = A := by
  funext y z
  simp [residual,h]

theorem expand (vertices rows : List (Fin n)) :
    Eliminate.eliminate vertices (x :: rows) A =
      attach A x (Eliminate.eliminate vertices rows (residual A x)) := by
  by_cases h : A x x = 0
  · rw [attach_zero h,residual_zero h,Eliminate.eliminate,ite_eq_left h]
  · simp only [Eliminate.eliminate,ite_eq_right h,Eliminate.column_map]
    rfl

theorem sizes {rows : List (Fin n)} (pos : 0 < k) (bound : maxPivotDigits (x :: rows) A ≤ k) :
    Digits.depth (coeff A x) ≤ k ∧ maxPivotDigits rows (residual A x) ≤ k := by
  rw [maxPivotDigits] at bound
  split at bound
  · rename_i h
    rw [coeff,h,inv_zero,residual_zero h]
    exact ⟨pos,bound⟩
  · exact max_le_iff.mp bound

def Stack (s : Scores.State) (p : ℕ) (F : Factor n) :=
  ∀ (u : Fin F.1) (y : Fin n), s.mem (p+(y.val+n*u.val)) = .inr (F.2 y u)

theorem Stack.array {F : Factor n} (h : Stack s p F) (fit : p+F.1*n < 2^w) :
    ArrayAt s w p (flat (Matrix.of fun i y => F.2 y i)) := by
  refine flat_of_rows fit fun i y => ?_
  rw [show p+i.val*n+y.val = p+(y.val+n*i.val) by ring]
  exact h i y

theorem stack_join {F : Factor n} (left : Stack a p F)
    (right : ArrayAt a w (p+F.1*n) (block A x)) : Stack a p (attach A x F) := by
  unfold Stack attach
  dsimp only
  refine Fin.addCases (fun u y => ?_) (fun u y => ?_)
  · rw [Fin.append_left]
    exact left u y
  · rw [Fin.append_right]
    have e := right.cell (finProdFinEquiv (u,y))
    rw [block,flat_apply] at e
    change a.mem (p+F.1*n+(y.val+n*u.val)) = _ at e
    rw [Fin.val_natAdd,show p+(y.val+n*(F.1+u.val)) = p+F.1*n+(y.val+n*u.val) by ring]
    exact e

end SC.GramRAM

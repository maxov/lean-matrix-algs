import AlgorithmMath.Graph.Electrical.Basic

/-! Power iteration on a fixed shifted system. Test after each solve and
stop at the first nonzero output whose energy is at most its squared norm. -/
namespace GraphAlgorithms.Electrical.Power
open MatrixAlgorithms (Vec)
open scoped Matrix
noncomputable section

variable {n m : ℕ} (G : Graph n m) (x : Vec n)

def center : Vec n := fun i => x i - (∑ j, x j) / n

def iter : ℕ → Vec n
  | 0 => center x
  | i+1 => P G *ᵥ iter i

def Good (y : Vec n) := 0 < dotProduct y y ∧ G.energy y ≤ dotProduct y y

theorem good_iff (y : Vec n) (sol : (1+G.lap) *ᵥ y = x) :
    Good G y ↔ 0 < dotProduct y y + dotProduct y y ∧
      dotProduct y x ≤ dotProduct y y + dotProduct y y := by
  rw [Good,← sol,Matrix.add_mulVec, Matrix.one_mulVec,dotProduct_add,Graph.energy]
  constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith

def hit (j : ℕ) := Good G (iter G x (j+1))
def found (k : ℕ) := ∃ i, i < k ∧ hit G x i

open Classical in
def count (k : ℕ) := if h : found G x k then Nat.find h + 1 else k

open Classical in
def flag (k : ℕ) : ℕ := if found G x k then 1 else 0

theorem count_spec (k : ℕ) :
    count G x k ≤ k ∧ (∀ i, i+1 < count G x k → ¬hit G x i) ∧
      ((flag G x k = 0 ∧ count G x k = k ∧ ∀ i < k, ¬hit G x i) ∨
       (flag G x k = 1 ∧ ∃ i, count G x k = i+1 ∧ hit G x i)) := by
  classical
  by_cases h : found G x k
  · have a := Nat.find_spec h
    rw [count,dite_eq_left h,flag,ite_eq_left h]
    exact ⟨a.1,fun i hi e => Nat.find_min h (by omega : i < Nat.find h) ⟨by omega,e⟩,
      .inr ⟨rfl,_,rfl,a.2⟩⟩
  · have no : ∀ i < k, ¬ hit G x i := fun i lt e => h ⟨i,lt,e⟩
    rw [count,dite_eq_right h,flag,ite_eq_right h]
    exact ⟨le_rfl,fun i hi => no i (by omega),.inl ⟨rfl,rfl,no⟩⟩

end
end GraphAlgorithms.Electrical.Power

import AlgorithmMath.Graph.Sweep.Basic

/-! Find the first acceptable threshold in decreasing order of the
positive squared part, then decreasing order of the negative squared part.
This needs just one increasing scan through the strict breaks. -/
namespace GraphAlgorithms.Sweep
open MatrixAlgorithms (Vec)
noncomputable section
variable {n m k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {A : ℝ}

def Eligible (G : Graph n m) (x : Vec n) (π : Order n) (A : ℝ) (k : ℕ) :=
  Gap x π k ∧ price G π k ≤ A

def Earlier (n p j : ℕ) := if n < j+j then j ≤ p else p ≤ j ∨ n < p+p

structure First (G : Graph n m) (x : Vec n) (π : Order n) (A : ℝ) (k p : ℕ) : Prop where
  le : p ≤ k
  valid : p ≠ 0 → Eligible G x π A p
  before : ∀ j ≤ k, Eligible G x π A j → p ≠ 0 ∧ Earlier n p j

theorem First.miss (h : First G x π A k p) (no : ¬ Eligible G x π A (k+1)) :
    First G x π A (k+1) p := by
  refine ⟨h.le.trans (Nat.le_succ _),h.valid,fun j hj g => h.before j ?_ g⟩
  have : j ≠ k+1 := fun e => no (e ▸ g)
  omega

theorem First.take (h : First G x π A k p) (yes : Eligible G x π A (k+1))
    (win : p = 0 ∨ n < k+1+(k+1)) : First G x π A (k+1) (k+1) := by
  refine ⟨le_rfl,fun _ => yes,?_⟩
  intro j hj g
  have : j ≤ k → p ≠ 0 := fun le => (h.before j le g).1
  exact ⟨by omega,by unfold Earlier; split <;> omega⟩

theorem First.stay (h : First G x π A k p) (pos : p ≠ 0) (low : k+1+(k+1) ≤ n) :
    First G x π A (k+1) p := by
  have := h.le
  refine ⟨by omega,h.valid,?_⟩
  intro j hj good
  by_cases le : j ≤ k
  · exact h.before _ le good
  exact ⟨pos,by unfold Earlier; split <;> omega⟩

end
end GraphAlgorithms.Sweep

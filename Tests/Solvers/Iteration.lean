import Algorithms.Solvers.Richardson.Program

open MatrixAlgorithms MatrixAlgorithms.Operator

-- Solve a shifted system with a supplied diagonal preconditioner.
-- No convergence assumption is needed to price the requested iterations.
variable {F : Shape} {n : ℕ} (A : Plan F) (a : F n n) (μ : ℝ)
    (p x b : Vec n) (η : ℝ) (k : ℕ)

example {T w : ℕ}
    (fit : Solver.Fits A.shift diagonal.plan
      (Solver.diagonalProblem (shiftInput a μ) p x b η k) w)
    (price : ∀ v, A.cost a v ≤ T) :
    Solver.ReturnsWithin A.shift diagonal.plan
      (Solver.diagonalProblem (shiftInput a μ) p x b η k) w
      (k*(T+25*n+88+31*n+37)+23) := by
  apply Solver.diagonal_time A.shift _ fit
  intro v
  rw [Plan.cost_shift]
  exact Nat.add_le_add_right (Nat.add_le_add_right (price v) _) _

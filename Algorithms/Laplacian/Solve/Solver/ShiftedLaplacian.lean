import Algorithms.Graph.Incidence.Incidence
import Algorithms.Graph.Incidence.Transpose
import Algorithms.Matrix.Operator.Normal
import Algorithms.Solvers.Richardson.Program

/-! The same normal equation construction with an implicit incidence
matrix. The two orientations share an edge list. -/
namespace GraphAlgorithms.ShiftedLap
open MatrixAlgorithms MatrixAlgorithms.Operator
open scoped Matrix
noncomputable section
variable {m n : ℕ}

def op := weightedNormal Edges.incidence.plan Edges.transpose.plan (by intros; rfl)
def data (G : Graph n m) (μ : ℝ) :=
  weights (F := fun m n => Graph n m) (n := n) G G.weight μ

theorem action (G : Graph n m) (μ : ℝ) :
    op.action (data G μ) = (G.lap + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVecLin := by
  rw [Graph.lap,← Matrix.mul_assoc]
  apply LinearMap.ext
  intro x
  exact (normal_apply G.incidence G.weight μ x).symm

theorem query_cost (G : Graph n m) (μ : ℝ) (x : Vec n) :
    op.cost (data G μ) x = 54*m+36*n+241 := by
  simp [op,data,weightedNormal,weights]
  simp [Edges.incidence,Edges.transpose]
  omega

def problem (G : Graph n m) (μ : ℝ) (p x b : Vec n) (η : ℝ) (k : ℕ) :
    Preconditioned.Input (Shifted (fun m n => Graph n m)) Diag :=
  Solver.diagonalProblem (data G μ) p x b η k

theorem solve_time (G : Graph n m) (μ : ℝ) (p x b : Vec n) (η : ℝ) (k : ℕ) {w : ℕ}
    (fit : Solver.Fits op diagonal.plan (problem G μ p x b η k) w) :
    Solver.ReturnsWithin op diagonal.plan (problem G μ p x b η k) w
      (k*(54*m+67*n+278)+23) := by
  rw [show 54*m+67*n+278 = 54*m+36*n+241 + 31*n + 37 by omega]
  exact Solver.diagonal_time op _ fit (fun v => (query_cost G μ v).le)

end
end GraphAlgorithms.ShiftedLap

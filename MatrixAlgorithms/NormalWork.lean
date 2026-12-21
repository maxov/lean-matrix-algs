import MatrixAlgorithms.Normal
import MatrixAlgorithms.OperatorCost
import MatrixAlgorithms.PlanSolver
import MatrixAlgorithms.OperatorQuery

/-!
# Solving shifted normal equations

Start with two certified views of one rectangular operator. Compose them with
a diagonal and a shift, then supply that plan and a diagonal preconditioner
to the iterative solver. No matrix product or transpose is materialized.
-/
namespace MatrixAlgorithms
open Operator
open scoped Matrix
noncomputable section

namespace Operator
abbrev Shifted (F : Shape) (m n : ℕ) :=
  Sandwich F Diag m n × (ℝ × PLift (m = n))

def weightedNormal {F : Shape} (A : Plan F) (B : Plan (fun m n => F n m))
    (same : ∀ {m n} (a : F m n), B.cells a = A.cells a) : Plan (Shifted F) :=
  (A.sandwich diagonal.plan B same).shift

def weights {F : Shape} {m n : ℕ} (a : F m n) (d : Vec m) (μ : ℝ) : Shifted F n n :=
  (⟨rfl,m,a,⟨rfl,d⟩⟩,μ,⟨rfl⟩)

end Operator

namespace Normal
variable {m n z : ℕ}

def op := weightedNormal triples.plan triplesTranspose.plan (by intros; rfl)

def data (A : COO m n z) (d : Vec m) (μ : ℝ) :=
  weights (F := Entries) (n := n) ⟨z,A⟩ d μ

theorem action (A : COO m n z) (d : Vec m) (μ : ℝ) :
    op.action (data A d μ) = (normal A.matrix d μ).mulVecLin := by
  apply LinearMap.ext
  intro x
  rw [normal_apply]
  rfl

theorem query_cost (A : COO m n z) (d : Vec m) (μ : ℝ) (x : Vec n) :
    op.cost (data A d μ) x = 21*m+36*n+32*z+245 := by
  simp [op,data,weightedNormal,weights]
  omega

/-- The single stored coordinate table is followed by the diagonal. The
remaining cells are the shift and constant-size metadata. -/
theorem storage (A : COO m n z) (d : Vec m) (μ : ℝ) :
    (op.cells (data A d μ)).length = 3*z+m+11 := by
  change (Plan.link n (.inl m :: .inl 2 :: Plan.link m (COO.triplesEnc.encode A.triples)
    (vectorEnc.encode (List.ofFn d))) [.inr μ]).length = _
  rw [Plan.link_length,List.length_cons,List.length_cons,Plan.link_length,COO.triples_length,
    vector_length,List.length_singleton]
  unfold COO.height COO.weights COO.columns
  omega

abbrev problem (A : COO m n z) (d : Vec m) (μ : ℝ) (p x b : Vec n) (η : ℝ) (k : ℕ) :
    Preconditioned.Input (Shifted Entries) Diag :=
  ⟨n,data A d μ,⟨rfl,p⟩,x,b,η,k⟩

variable (A : COO m n z) (d : Vec m) (μ : ℝ) (p x b : Vec n) (η : ℝ) (k : ℕ)

theorem solution :
    Solver.solve op diagonal.plan (problem A d μ p x b η k) =
      List.ofFn (richardson (normal A.matrix d μ).mulVecLin (Matrix.diagonal p).mulVecLin b x η k) := by
  rw [← action]
  rfl

theorem solve_time {w : ℕ}
    (fit : Solver.Fits op diagonal.plan (problem A d μ p x b η k) w) :
    Solver.ReturnsWithin op diagonal.plan (problem A d μ p x b η k) w
      (k*(21*m+67*n+32*z+282)+23) := by
  rw [show 21*m+67*n+32*z+282 = 21*m+36*n+32*z+245 + (10*n+4) + 21*n + 33 by omega]
  exact Solver.solve_time op diagonal.plan _ fit (fun v => (query_cost A d μ v).le)
    (fun _ => le_rfl)

/-- Reuse the mathematical contraction analysis without analyzing any implementation. -/
theorem error (target : Vec n) (ρ : ℝ) (sol : (normal A.matrix d μ).mulVecLin target = b)
    (contract : Richardson.Contract (normal A.matrix d μ).mulVecLin
      (Matrix.diagonal p).mulVecLin η ρ) :
    Richardson.l2 (Solver.iterate op diagonal.plan (problem A d μ p x b η k) k - target)
      ≤ ρ^k * Richardson.l2 (x-target) := by
  have h := Richardson.convergence _ _ b x target η ρ sol contract k
  rw [← action] at h
  exact h

end Normal
end
end MatrixAlgorithms

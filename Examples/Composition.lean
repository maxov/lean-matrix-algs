import Algorithms.Solvers.Richardson.Program

/-! Richardson iteration on a product A B. The program applies B and then A
without constructing their matrix product. The preconditioner P is a third
priced operator. Only its action and a bound on its price are needed here. -/

namespace Examples.Composition
open MatrixAlgorithms MatrixAlgorithms.Operator
noncomputable section

variable {F G H : Shape} (A : Plan F) (B : Plan G) (P : Plan H)
  {m n : ℕ} (a : F n m) (b : G m n) (p : H n n) (x r : Vec n) (k : ℕ)

def request : Preconditioned.Input (Chain F G) H :=
  ⟨n, Chain.of a b, p, x, r, 1, k⟩

-- Check that the proof uses the public rules even when implementation details are hidden.
attribute [local irreducible] Plan.comp Solver.solve Solver.Fits Solver.ReturnsWithin

/-- The extra 7n + 60 pays for composition, including moving the result.
Each iteration also pays 21n + 33. The final 23 covers setup, exit and halt. -/
theorem iterate_product {w T U V : ℕ}
    (fit : Solver.Fits (A.comp B) P (request a b p x r k) w)
    (outer : ∀ v, A.cost a v ≤ T) (inner : ∀ v, B.cost b v ≤ U)
    (pre : ∀ v, P.cost p v ≤ V) :
    Solver.solve (A.comp B) P (request a b p x r k) =
      List.ofFn ((fun v => v + P.action p (r - A.action a (B.action b v)))^[k] x) ∧
    Solver.ReturnsWithin (A.comp B) P (request a b p x r k) w
      (k * (U + T + 7*n + 60 + V + 21*n + 33) + 23) := by
  have price (v : Vec n) : (A.comp B).cost (Chain.of a b) v ≤ U + T + 7*n + 60 := by
    rw [Plan.cost_comp]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (inner v) (outer _)) _) _
  simpa only [request, Plan.action_comp, Chain.of, LinearMap.comp_apply] using
    Solver.correction (A.comp B) P _ fit rfl price pre

end
end Examples.Composition

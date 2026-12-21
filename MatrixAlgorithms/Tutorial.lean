import MatrixAlgorithms.Reductions
import MatrixAlgorithms.StoredPair
import MatrixAlgorithms.PlanSolver

/-!
# Two client proofs

Use a scalar expression when one vector pass suffices. Keep the two passes
separate when the intermediate vector is also needed. For a solver, start
with the two linear maps and a bound on the price of each query.
-/
namespace MatrixAlgorithms.Tutorial
open MatrixAlgorithms.Vector Pipeline Operator Cslib.GenericRAM.Algebraic
noncomputable section

/-- Weighted error when the weight is the squared reference entry. -/
def error (a : PairInput) := ∑ i, (a.x i - a.y i)^2 * a.y i ^ 2

def term : Scalar (fun x y => (x-y)^2 * y^2) := by compile_scalar

theorem linear : RealComputableInO error (· + 1) PairInput.n := term.sum_work

theorem fused (n : ℕ) : term.steps n = 12*n+11 := rfl

/-- Both passes have their own certified implementations. -/
def separate := mapSum differenceSquared weightedSquare

theorem separate_cost (a : PairInput) : separate.cost a + 1 = 21*a.n+14 :=
  Pipeline.time differenceSquared weightedSquare a

theorem saving (a : PairInput) :
    error a = sumPairs (fun x y => x*y^2) (replace (fun x y => (x-y)^2) a) ∧
    term.steps a.n + (9*a.n+3) = separate.cost a + 1 :=
  fusion differenceSquared weightedSquare a

theorem reloading (a : PairInput) :
    (reloadSum differenceSquared weightedSquare).cost a = separate.cost a + 5 :=
  reload_time differenceSquared weightedSquare a

/- Use a plan for a dense matrix, a graph or a composition. The same proof
works for any certified implementation with the stated prices. -/
section Solver
variable {F G : Shape} (A : Plan F) (B : Plan G) {n : ℕ}
    (a : F n n) (d : G n n) (x b : Vec n) (k : ℕ)

def request : Preconditioned.Input F G := ⟨n,a,d,x,b,1,k⟩

theorem correction {T U w : ℕ} (fit : Solver.Fits A B (request a d x b k) w)
    (left : ∀ v, A.cost a v ≤ T) (right : ∀ v, B.cost d v ≤ U) :
    Solver.solve A B (request a d x b k) =
      List.ofFn ((fun v => v + B.action d (b - A.action a v))^[k] x) ∧
    Solver.ReturnsWithin A B (request a d x b k) w (k*(T+U+21*n+33)+23) := by
  refine ⟨?_, Solver.solve_time A B _ fit left right⟩
  simp only [Solver.solve,Solver.iterate,request,richardson,one_smul]

end Solver
end
end MatrixAlgorithms.Tutorial

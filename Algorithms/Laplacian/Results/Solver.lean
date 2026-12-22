import Algorithms.Laplacian.Execution.Result
import Algorithms.Laplacian.Solve.Charges

/-! Kyng–Sachdeva 1.2 with the Laplacian pseudoinverse as reference. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Online Setup
noncomputable section
variable {n m : ℕ} {G : Graph n m} {δ η ε : ℝ}
open Matrix

def solveJob (G : Graph n m) (b : Vec n) (kind : Words.Source) (δ ε : ℝ) (x : Vec n) : Job n :=
  let s := device kind n m δ (1/2) ε
  ⟨s,precision ε,queryPlan kind n m δ ε,Setup.solver,17,4,Setup.start G b δ (1/2) ε,
    SolveRep G b (precision ε) s.width,HasAnswer n s.width,Energy G x ε s.width⟩

/-- Theorem 1.2 with a quantified confidence exponent. The inverse is a
reference value only. It occurs in the output predicate of solveJob. -/
theorem theorem12 (G : Graph n m) (b : Vec n) (kind : Words.Source)
    (conn : G.PositiveConnected) (hn : 1 < n) (sum : ∑ i, b i = 0)
    (hd : 1 < δ) (ep : 0 < ε) :
    let B := Graph.pinv conn (by omega)
    IsMoorePenrose G.lap B ∧ ResultBound G δ (1/2) (solveJob G b kind δ ε (B *ᵥ b)) := by
  refine ⟨Graph.pinv_spec conn _,?_⟩
  exact ResultBound.of_verified hn hd (by norm_num) (Radix.vertices_le G (conn.covers hn))
    (as_inverse conn (by omega) sum (solver_spec G b kind hn δ ep)) (query_charges hn m δ ε kind)

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

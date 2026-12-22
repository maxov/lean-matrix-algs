import Algorithms.Laplacian.Execution.Setup.Work
import Algorithms.Laplacian.Solve.Setup

/-! Charge the extra refinement iterations with the same stored factor. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

variable {r k p : ℕ} {src : Online.Source} {plan : Plan}

theorem query_charges (hn : 1 < n) (m : ℕ) (δ ε : ℝ) (kind : Words.Source) :
    Charges (device kind n m δ (1/2) ε) n ((m+n)*copies n δ (1/2))
      (precision ε) (queryPlan kind n m δ ε) := by
  have he : (0:ℝ) < 1/2 := by norm_num
  apply charges hn (pos n δ he)
  · have b := setup_bound hn m δ ε he
    simp only [queryPlan,addTime,solvePlan]
    omega
  exact le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup

import Algorithms.Laplacian.Execution.Setup.Install
import Algorithms.Laplacian.Execution.Interpret

/-! Initial state, cost and per-call risk for both pivot policies. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

def start (G : Graph n m) (b : Vec n) (δ η ε : ℝ) : Flat.State 24 :=
  (0,MatrixAlgorithms.initial (raw G b δ η ε))

def addTime (t : ℕ) (plan : Plan) : Plan := ⟨t+plan.base,plan.perDraw⟩

def buildPlan (kind : Words.Source) (n m : ℕ) (δ η : ℝ) :=
  addTime (prefixTime n m δ η 1) (factorPlan (device kind n m δ η 1) n m (copies n δ η))

def risk (n m : ℕ) (δ η : ℝ) := hazard ((m+n)*copies n δ η) (exponent n δ)

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup

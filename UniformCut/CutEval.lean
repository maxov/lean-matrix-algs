import UniformCut.Score
import GraphAlgorithms.Banked.CutEval

namespace UniformCut.RAM
open RealRAM Sides
noncomputable section

variable {n m : ℕ}

/-- The membership vector is supplied in bank 1. Converting an output list to
that layout lies outside the evaluator's time bound. -/
theorem evaluate_spec (G : RealRAM.Graph n m) (S : Side ℝ (List.finRange n)) :
    Hoare Cut.evaluate (fun s => G.Stored s ∧ Holds 1 (Current.indicator S.val) s)
      (fun t => t.scalar 2 0 = cost (List.finRange m) G.weight G.src G.dst S.val ∧
        t.scalar 3 0 = bal ℝ (List.finRange n) S.val ∧
        t.scalar 4 0 = value (List.finRange n) (List.finRange m) G.weight G.src G.dst S)
      (Cut.time n m) := by
  simp only [indicator_eq, cost_eq, bal_eq _ S.property.1, value_eq]
  exact Cut.evaluate_spec G S.val.toFinset

end
end UniformCut.RAM

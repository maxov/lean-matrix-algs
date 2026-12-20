import GraphAlgorithms.Banked.SweepSort
import GraphAlgorithms.Banked.CutEval

/-! Return both the winning side and its score. The evaluator expects the
indicator in real bank 1 and overwrites bank 4, so the copy is essential. -/
namespace RealRAM.Sweep
noncomputable section
variable {n m : ℕ}

def scored := program ;; copyVec 4 1 ;; Cut.evaluate

def scoredTime (n m : ℕ) := time n m + ((3 + n*6) + Cut.time n m)

theorem scored_spec (G : Graph n m) (x : Vec n) (nonconst : ∃ i j, x i < x j) :
    Hoare scored (fun s => G.Stored s ∧ Holds 1 x s)
      (fun t => G.Stored t ∧ ∃ S, Best G x S ∧ (∃ μ, Median x μ ∧ BestAt G x μ S) ∧
        Holds 1 (Cut.indicator S) t ∧ Cut.output (Cut.score G S) t)
      (scoredTime n m) := by
  apply (program_spec G x nonconst).bind
  rintro s ⟨g,S,b,med,h⟩
  apply (copy_spec s 4 1 _ g.vertices h).seq
  apply (Cut.evaluate_keep G S).weaken _ _ le_rfl
  · rintro t ⟨f,y⟩
    exact ⟨g.keep f (by decide),y⟩
  · rintro t ⟨gt,y,score⟩
    exact ⟨gt,S,b,med,y,score⟩

theorem scored_bound (n m : ℕ) :
    scoredTime n m ≤ 80 + 320*n + 93*(n*Nat.log 2 n) + 85*m := by
  have := time_bound n m
  unfold scoredTime Cut.time
  omega

end
end RealRAM.Sweep

import Algorithms.Foundations.Probability.Trajectory
import Algorithms.Graph.Congestion.Theory.Reduction
import Algorithms.Graph.Congestion.Charges

/-! Per-tape execution certificates for the construction. The external
fair price applies only on supplied prefixes. No independence of the
costs, stopping times or successful visits is needed. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
  (G : Network V E) (b k w : ℕ) (fee : FairFee V) (H : ℕ)

def ConstructionRun (t : Tape V b k) :=
  Charged (G.advance b k)
    (fun s => G.TrialRun s.1 b k w fee H (depth b) univ) b ([],[]) t

variable {G b k w fee} {F : ℕ}

theorem Input.charged (g : G.Input b)
    (price : G.Priced b k fee F) (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w)
    {t : Tape V b k} (ok : During (G.advance b k) (G.supplied b k) b ([],[]) t) :
    ∃ cost, G.ConstructionRun b k w fee H t cost ∧
      cost ≤ ((G.generate b k t).2.map (G.visitBudget b k F H)).sum := by
  let account (s : Record V) := (s.2.map (G.visitBudget b k F H)).sum
  let I (i : ℕ) (s : Record V) := s.1.length = i
  let run (s : Record V) := G.TrialRun s.1 b k w fee H (depth b) univ
  have next : ∀ j, j < 0+b → ∀ s, I j s → ∀ a, G.supplied b k s a →
      I (j+1) (G.advance b k s a) ∧ ∃ u, run s a u ∧
        account s + u ≤ account (G.advance b k s a) := by
    intro j hj s size a provision
    have len : s.1.length ≤ b := by unfold I at size; omega
    obtain ⟨u,proof,le⟩ := g.trial_run H len price wide (depth b) univ a provision
    refine ⟨by simpa [I,advance] using size,u,proof,?_⟩
    simp only [account,advance,List.map_append,List.sum_append]
    exact Nat.add_le_add_left le _
  obtain ⟨u,proof,le⟩ := charged_of_during (I := I) account next (i := 0) rfl ok
  exact ⟨u,proof,(Nat.le_add_left _ _).trans le⟩

/-- One event for the all-demand guarantee and for the metered
construction on the same tape, under a given fair fee schedule. -/
theorem Input.metered (g : G.Input b)
    (price : G.Priced b (confidence b b) fee F)
    (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w) :
    let k := confidence b b
    risk (fun t : Tape V b k =>
      G.Approximates (levels id (G.generate b k t).1) (qualityBound b k) ∧
      qualityBound b k ≤ 2^56*(b:ℝ)^7 ∧
      ∃ cost, G.ConstructionRun b k w fee H t cost ∧
        cost ≤ constructionBudget b k F H (Fintype.card V) (Fintype.card E)) ≤ 1/2^b := by
  apply le_trans _ g.approximator
  apply risk_mono
  rintro t ⟨_,_,good,quality,ok,work⟩
  obtain ⟨u,run,le⟩ := g.charged H price wide ok
  exact ⟨good,quality,u,run,le.trans (work F H)⟩

end GraphAlgorithms.Congestion.Network

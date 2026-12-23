import Algorithms.Graph.Congestion.Theory.Maximum
import Algorithms.Graph.FairFlow.Theory.Validation

/-! A checkable primal and dual certificate for approximate maximum flow.
The gap is measured on the whole cut. This permits feasible approximate
solutions with unsaturated crossing edges. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) (s t : V) (ε : ℝ) (S : Finset V) (f : E → ℝ)

def penalty := max (G.cut S - (1+ε)*G.sent S f) 0

def valid : Bool := decide (G.scoreWith s t S f (penalty G ε S f) = 0)

theorem valid_iff (pos : 0 < ε) : valid G s t ε S f = true ↔
    Separates s t S ∧ G.ApproxMax s t ε (G.sent S f) f ∧ G.cut S ≤ (1+ε)*G.sent S f := by
  rw [valid,decide_eq_true_eq,penalty,G.scoreWith_zero _ _ _ _ (le_max_right _ _)]
  constructor
  · rintro ⟨sep,load,mass,pen⟩
    have cover := sub_nonpos.mp ((le_max_left _ _).trans pen.le)
    have nn := nonneg_of_mul_nonneg_right ((G.cut_nonneg _).trans cover) (by linarith)
    exact ⟨sep,⟨nn,load,mass,fun _ h => (value_le_cut sep h).trans cover⟩,cover⟩
  rintro ⟨sep,ans,cut⟩
  exact ⟨sep,ans.2.1,ans.2.2.1,max_eq_right (sub_nonpos.mpr cut)⟩

theorem valid_of_approx (pos : 0 < ε) {q : ℝ} (sep : Separates s t S)
    (ans : G.ApproxMax s t ε q f) (cut : G.cut S ≤ (1+ε)*q) : valid G s t ε S f = true := by
  rw [valid_iff _ _ _ _ _ _ pos,G.sent_eq s t S f sep ans.2.2.1]
  exact ⟨sep,ans,cut⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex

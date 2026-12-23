import Algorithms.Graph.FairFlow.ApproximatorRun

/-! Build once, then test any finite batch of demands with the same operator.
Each product starts from the encoded coordinate table and its own input.
The flows below witness feasibility. The program need only compute the products. -/
noncomputable section
namespace Examples.Congestion
open GraphAlgorithms.Congestion GraphAlgorithms.Congestion.Network MatrixAlgorithms

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (G : Network V E)

def ServesBatches (ps : List (V → V)) :=
  let b := G.autoBits
  ∀ (q : ℕ) (d : Fin q → V → ℝ) (r : Fin q → ℝ), (∀ i, 0 ≤ r i) →
    ∃ y : Fin q → Vec (Fintype.card (Row ps)),
      (∀ i, Multiply (G.operator ps) (fairWidth b) (COO.flatten (d i)) (y i)
        (20*((b+1)*Fintype.card V) + 25)) ∧
      (∀ i, G.Routes (d i) (r i) → G.Passes ps (y i) (r i)) ∧
      ((∀ i, G.Passes ps (y i) (r i)) →
        ∃ f : Fin q → E → ℝ, (∀ i, G.net (f i) = d i) ∧
          ∀ e, ∑ i, |f i e| ≤ (∑ i, r i) * (2^56*(b:ℝ)^7) * G.cap e)

attribute [local irreducible] ReturnsRows ApproxOutput approximatorRun Multiply

/-- The batch size and demands may depend on the returned rows. The build's
failure probability is paid once, even for zero capacities or an empty batch. -/
theorem build_once :
    G.approximatorTime ≤ 2^560*G.autoBits^51*(Fintype.card V+2*Fintype.card E+1) ∧
    G.approximatorRun.expectReal (fun a => a.result.elim 1
      (fun y => RAMLib.Random.miss (G.ReturnsRows y (ServesBatches G)))) ≤ 1/2^G.autoBits := by
  refine ⟨G.approximator_time, G.approximator_returns _ ?_⟩
  intro b k ps len _ quality queries q d r nonneg
  choose y run good using fun i => queries.forward (d i)
  refine ⟨y,?_,fun i => (good i _ (nonneg i)).1,?_⟩
  · intro i
    simpa only [memberships_eq,Finset.card_univ,len] using run i
  intro pass
  choose f net bound using fun i => (good i _ (nonneg i)).2 (pass i)
  refine ⟨f,net,fun e => ?_⟩
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    (bound i).mono (mul_le_mul_of_nonneg_left quality (nonneg i)) e

end Examples.Congestion

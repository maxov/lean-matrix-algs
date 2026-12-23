import Algorithms.Graph.FairFlow.Respond

/-! Commit one response in place, using the gain vector and the running count. The same update applies to successful probe rounds. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}

def commit (counter : Slot) : Workspace.Program :=
  .seq (zip 36 39 38 20 25 20 multiplyGain) (zip 35 counter 38 21 23 21 Workspace.average)

structure Vectors (a : ℕ) (s : Machine) (y : I × Bool → ℝ) (g : E → ℝ) : Prop where
  weights : Stored a s 20 (signedVector y)
  mean : Stored a s 21 (COO.flatten g)

theorem commit_spec {counter : Slot} {gain : I × Bool → ℝ} (h : Inputs G C T w a s)
    (idx : get s counter = .inr (i : ℝ)) (v : Vectors a s y g)
    (flow : Stored a s 23 (COO.flatten f)) (payoff : Stored a s 25 (signedVector gain)) :
    ∃ t, ExecWithin w (commit counter) s t (commitTime G C) ∧
      Vectors a t (Weights.update (rate T) y gain) (blend i g f) ∧ Before a s t 20 := by
  obtain ⟨u,run,out,first⟩ := zip_spec (k := 20)
    (v := signedVector (Weights.update (rate T) y gain)) (multiplyGain_spec (rate T))
    h.ready h.tests v.weights payoff h.rateAt h.one rfl
  have z := h.before (first.before le_rfl) (by decide)
  obtain ⟨t,pass,avg,second⟩ := zip_spec (k := 21) (v := COO.flatten (blend i g f))
    (average_spec i) z.ready z.edges (first.vector v.mean (by decide))
    (first.vector flow (by decide)) ((congrFun first.regs _).trans idx) z.one rfl
  refine ⟨_,(run.seq pass).mono ?_,⟨second.vector out (by decide),avg⟩,
    (first.before le_rfl).thenWrite second (by decide)⟩
  simp only [commitTime,Fintype.card_prod,Fintype.card_bool]
  omega

def turn : Workspace.Program := .seq respond (.seq score (commit 63))

theorem turn_spec (h : Inputs G C T w a s) (demand : Stored a s 5 (COO.flatten d))
    (idx : get s 63 = .inr (i : ℝ)) (v : Vectors a s y g) :
    let f := G.downhill (G.prices C y)
    ∃ t, ExecWithin w turn s t (turnTime G C) ∧
      Vectors a t (Weights.update (rate T) y (G.readout C (d-G.net f))) (blend i g f) ∧
      Before a s t 20 := by
  obtain ⟨u,run,_,ans,first⟩ := respond_spec h v.weights
  obtain ⟨e,prod,payoff,second⟩ := score_spec (h.before first (by decide))
    (first.vector demand (by decide)) ans
  have prev := first.trans (second.shrink (by decide))
  obtain ⟨t,pass,out,last⟩ := commit_spec (h.before prev (by decide))
    ((congrFun prev.regs _).trans idx)
    ⟨prev.vector v.weights (by decide),prev.vector v.mean (by decide)⟩
    (second.vector ans (by decide)) payoff
  exact ⟨_,run.seq (prod.seq pass),out,(prev.shrink (by decide)).trans last⟩

end GraphAlgorithms.Congestion.Network.Balance

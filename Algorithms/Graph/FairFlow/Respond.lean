import Algorithms.Graph.FairFlow.Inputs

/-! Produce the downhill flow for the current weights, then score its residual with the original sparse matrices. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}

def respond : Workspace.Program :=
  .seq (applyOp 34 36 3 20 22 Operator.adjointCode) <| .seq (applyOp 35 34 2 22 23 Edges.incidence.code)
    (zip 35 37 37 4 23 23 flipBelow)

theorem respond_spec (h : Inputs G C T w a s) (wt : Stored a s 20 (signedVector y)) :
    ∃ t, ExecWithin w respond s t (responseTime G C) ∧
      Stored a t 22 (COO.flatten (G.prices C y)) ∧
      Stored a t 23 (COO.flatten (G.downhill (G.prices C y))) ∧ Before a s t 22 := by
  have price := G.balance_prices C y
  obtain ⟨u,run,out,first⟩ := h.testsAt.adjoint (k := 22)
    h.ready h.vertices h.tests wt h.vsize (by decide) (by decide) price
  have g := h.before (first.before le_rfl) (by decide)
  obtain ⟨v,prod,p,second⟩ := gradient_spec (k := 23)
    g.ready g.edges g.vertices g.net out h.capacities.size (by decide) (by decide)
  have z := g.before (second.before le_rfl) (by decide)
  obtain ⟨t,pass,res,third⟩ := zip_spec (k := 23) (v := COO.flatten (G.downhill (G.prices C y)))
    (flipBelow_spec 0 _) z.ready z.edges z.capacities p z.zero z.zero rfl
  refine ⟨_,(run.seq (prod.seq pass)).mono ?_,
    third.vector (second.vector out (by decide)) (by decide),res,
    ((first.before le_rfl).thenWrite second (by decide)).thenWrite third (by decide)⟩
  rw [responseTime,balance_size]
  omega

def score : Workspace.Program :=
  .seq (applyOp 34 35 2 23 24 Edges.transpose.code) <|
  .seq (zip 34 37 37 5 24 24 (.op (.alu .sub 8 ![8,9])))
    (applyOp 36 34 3 24 25 Operator.sparse)

theorem score_spec (h : Inputs G C T w a s) (demand : Stored a s 5 (COO.flatten d))
    (flow : Stored a s 23 (COO.flatten f)) :
    ∃ t, ExecWithin w score s t (scoreTime G C) ∧
      Stored a t 25 (signedVector (G.readout C (d-G.net f))) ∧ Before a s t 24 := by
  obtain ⟨u,run,out,first⟩ := net_spec (k := 24)
    h.ready h.vertices h.edges h.net flow h.vsize (by decide) (by decide)
  have r := h.before (first.before le_rfl) (by decide)
  obtain ⟨v,pass,res,second⟩ := zip_spec (k := 24) (v := COO.flatten (d-G.net f))
    (PairOp.of_binary Kernel.subtract _ _) r.ready r.vertices
    (first.vector demand (by decide)) out r.zero r.zero rfl
  have z := r.before (second.before le_rfl) (by decide)
  obtain ⟨t,prod,p,third⟩ := z.testsAt.forward (k := 25)
    z.ready z.tests z.vertices res h.isize (by decide) (by decide)
    (G.balance_readout C (d-G.net f))
  refine ⟨_,(run.seq (pass.seq prod)).mono ?_,p,
    ((first.before le_rfl).thenWrite second le_rfl).thenWrite third (by decide)⟩
  rw [scoreTime,balance_size]
  simp only [Fintype.card_prod,Fintype.card_bool]
  omega

end GraphAlgorithms.Congestion.Network.Balance

import Algorithms.Graph.FairFlow.TradeTest

/-! Both sides of the trade test subtract a terminal demand from a flow divergence. The successful side also evaluates the test rows and commits the response. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}


variable {q : ℝ} {l : Slot}

def discrepancy (l : Slot) (src : Page := 23) : Workspace.Program :=
  .seq (applyOp 34 35 2 src 24 Edges.transpose.code) (zip 34 l 37 24 16 24 subtractMultiple)

def discrepancyTime (_G : Network V E) :=
  35 + 15*Fintype.card V + 23*Fintype.card E

theorem netDiff_spec {src : Page} (h : Inputs G C T w a s) (lt : src < 24)
    (term : Stored a s 16 (COO.flatten (Network.pair u v 1)))
    (flow : Stored a s src (COO.flatten f)) (amount : get s l = .inr q) :
    ∃ t, ExecWithin w (discrepancy l src) s t (discrepancyTime G) ∧
      Stored a t 24 (COO.flatten (G.net f - pair u v q)) ∧ Before a s t 24 := by
  obtain ⟨m,run,out,fr⟩ := net_spec (k := 24)
    h.ready h.vertices h.edges h.net flow h.vsize (by decide) lt
  have g := h.before (fr.before le_rfl) (by decide)
  obtain ⟨t,pass,res,second⟩ := zip_spec (k := 24) (v := COO.flatten (G.net f - pair u v q))
    (subtractMultiple_spec q _) g.ready g.vertices out (fr.vector term (by decide))
    ((congrFun fr.regs _).trans amount) g.zero (by
      funext i
      simp [COO.flatten,pair,mul_sub,mul_ite])
  refine ⟨t,(run.seq pass).mono ?_,res,(fr.before le_rfl).thenWrite second le_rfl⟩
  unfold discrepancyTime
  omega

theorem discrepancy_spec (h : Market G C T w a u v S r b s)
    (flow : Stored a s 23 (COO.flatten f)) (amount : get s l = .inr q) :
    ∃ t, ExecWithin w (discrepancy l) s t (discrepancyTime G) ∧
      Stored a t 24 (COO.flatten (G.net f - pair u v q)) ∧ Before a s t 24 :=
  netDiff_spec h.toInputs (by decide) h.pairAt flow amount

def acceptTrade : Workspace.Program :=
  .seq (inner 35 18 23 55) <| .seq (discrepancy 55) <|
    .seq (applyOp 36 34 3 24 25 Operator.sparse) (commit 60)

theorem acceptTrade_spec (h : Market G C T w a u v S r b s) (idx : get s 60 = .inr (i : ℝ))
    (vec : Vectors a s y g) (flow : Stored a s 23 (COO.flatten f)) :
    ∃ t, ExecWithin w acceptTrade s t (acceptTime G C) ∧ Band a s t 55 55 20 ∧
      Vectors a t (Weights.update (rate T) y (G.readout C (G.imbalance u v S f))) (blend i g f) := by
  obtain ⟨m,read,regs,mem⟩ := inner_spec h.ready h.edges h.crossAt flow 55
  rw [COO.dot_flatten] at read
  have e := ((unchanged (a := a) regs mem 24).band 55 55).set le_rfl le_rfl (G.sent S f)
  obtain ⟨d,run,err,k⟩ := discrepancy_spec (h.keep e (by decide) (by decide))
    (e.vector flow (by decide)) (get_put ..)
  have z := e.trans (k.band _ _)
  have a₁ := h.keep z (by decide) (by decide)
  obtain ⟨o,prod,gain,last⟩ := sparse_spec (k := 25) (A := G.balanceTable C)
    a₁.ready a₁.tests a₁.vertices a₁.testsAt err h.isize (by decide) (by decide)
    (G.balance_readout C (G.imbalance u v S f))
  have prev := z.write last (by decide)
  obtain ⟨t,pass,out,fr⟩ := commit_spec (h.keep prev (by decide) (by decide)).toInputs
    ((prev.upper _ (by decide)).trans idx)
    ⟨prev.vector vec.weights (by decide),prev.vector vec.mean (by decide)⟩
    (prev.vector flow (by decide)) gain
  refine ⟨_,(read.seq (run.seq (prod.seq pass))).mono ?_,
    (prev.relax le_rfl le_rfl (by decide)).trans (fr.band _ _),out⟩
  simp only [acceptTime,discrepancyTime,commitTime,balance_size,Fintype.card_prod,Fintype.card_bool]
  omega

end GraphAlgorithms.Congestion.Network.Balance

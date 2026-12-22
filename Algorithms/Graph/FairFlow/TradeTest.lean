import Algorithms.Graph.FairFlow.Theory.ProbeCost
import Algorithms.Graph.FairFlow.Trade

/-! Compute and score the best trade. The caller can accept the flow or use its price and the anchored potentials to find an improving cut. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

def testTrade : Workspace.Program :=
  .seq pricesAndGradient <| .seq propose <| .seq tradeFlow (inner 35 24 23 58)

theorem testTrade_spec (h : Market G C T w a u v S r b s) (hr : 0 ≤ r) (hb : 0 < b)
    (wt : Stored a s 20 (signedVector y)) :
    let p := anchored u v S (G.prices C y)
    let z := G.offer S r p b
    let f := G.trade S r p z.take
    ∃ t, ExecWithin w testTrade s t (testTime G C) ∧ Band a s t 55 58 22 ∧
      Stored a t 22 (COO.flatten p) ∧ Stored a t 23 (COO.flatten f) ∧
      get t 56 = .inr z.price ∧ get t 58 = .inr (∑ i, G.gradient p i * f i) := by
  intro p z f
  obtain ⟨a₁,run,e,prices,grad⟩ := pricesAndGradient_spec h wt
  obtain ⟨a₂,offer,k,price,shares⟩ := propose_spec (h.keep e (by decide) (by decide)) hr hb grad
  have prev : Band a s a₂ 55 58 22 :=
    (e.relax le_rfl (by decide) le_rfl).trans (k.relax (by decide) le_rfl (by decide))
  obtain ⟨a₃,trade,m,flow,gr⟩ := tradeFlow_spec (h.keep prev (by decide) (by decide))
    (k.vector grad (by decide)) shares
  have f₃ := prev.trans ((m.shrink (by decide)).band 55 58)
  have g := h.keep f₃ (by decide) (by decide)
  obtain ⟨a₄,dotRun,reg,mem⟩ := inner_spec g.ready g.edges gr flow 58
  rw [COO.dot_flatten] at dotRun
  let score := ∑ i, G.gradient p i * f i
  have endFrame := ((unchanged (a := a) reg mem 24).band 55 58).set (by decide) le_rfl score
  refine ⟨_,(run.seq (offer.seq (trade.seq dotRun))).mono ?_,
    f₃.trans (endFrame.relax le_rfl le_rfl (by decide)),
    endFrame.vector (m.vector (k.vector prices (by decide)) (by decide)) (by decide),
    endFrame.vector flow (by decide),(get_other _ _ (by decide)).trans
      ((congrFun reg _).trans ((congrFun m.regs _).trans price)),get_put ..⟩
  simp only [testTime,pricesTime,offerTime,allocationTime,weighTime,Tournament.priceTime,
    Tournament.weightedTime,Tournament.sort_bound]
  omega

end GraphAlgorithms.Congestion.Network.Balance

import Algorithms.Matrix.Workspace.Sweep
import Algorithms.Graph.FairFlow.Imbalance

/-! On rejection, use the supporting price to form a dual potential. The graph page also supplies both endpoints for discounted capacities. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}


variable {c : ℝ}

def dualFlow : Workspace.Program :=
  .seq (zip 34 56 37 22 17 22 multipleSub) <|
    .seq (applyOp 35 34 2 22 24 Edges.incidence.code) <|
    .seq (zip 35 47 37 4 18 23 scaleMarked) (zip 35 37 37 23 24 23 flipBelow)

def dualTime (_G : Network V E) := 48+11*Fintype.card V+39*Fintype.card E

theorem dualFlow_spec (h : Market G C T w a u v S r b s) (hr : 0 ≤ r)
    (prices : Stored a s 22 (COO.flatten p)) (price : get s 56 = .inr c) :
    let d := dualPrice S p c
    ∃ t, ExecWithin w dualFlow s t (dualTime G) ∧ Before a s t 22 ∧
      Stored a t 22 (COO.flatten d) ∧
      Stored a t 23 (COO.flatten ((G.discount S r hr).downhill d)) := by
  intro d
  obtain ⟨m,run,out,fr⟩ := zip_spec (k := 22) (v := COO.flatten d)
    (multipleSub_spec c _) h.ready h.vertices prices h.cutAt price h.zero (by
      funext i; simp [COO.flatten,d,dualPrice,indicator,mul_ite])
  have g := h.write fr (by decide)
  obtain ⟨z,prod,gr,e⟩ := gradient_spec (k := 24)
    g.ready g.edges g.vertices g.net out h.capacities.size (by decide) (by decide)
  have m₁ := g.write e (by decide)
  obtain ⟨o,change,cap,l⟩ := zip_spec (k := 23) (v := COO.flatten (G.discount S r hr).cap)
    (scaleMarked_spec r) m₁.ready m₁.edges m₁.capacities m₁.crossAt m₁.rateR m₁.zero rfl
  have m₂ := m₁.write l (by decide)
  obtain ⟨t,flip,res,last⟩ := zip_spec (k := 23)
    (v := COO.flatten ((G.discount S r hr).downhill d))
    (flipBelow_spec 0 _) m₂.ready m₂.edges cap (l.vector gr (by decide)) m₂.zero m₂.zero rfl
  have rest := ((e.before (by decide : (23 : Page) ≤ 24)).thenWrite l le_rfl).thenWrite last le_rfl
  refine ⟨t,(run.seq (prod.seq (change.seq flip))).mono ?_,
    (fr.before le_rfl).trans (rest.shrink (by decide)),rest.vector out (by decide),res⟩
  unfold dualTime
  omega

def rejectTrade : Workspace.Program :=
  .seq dualFlow <| .seq (discrepancy 50) <| .seq (rescale 34 43 22) (Workspace.sweep 34 22 24 25)

theorem rejectTrade_spec (h : Market G C T w a u v S r b s) (hr : 0 ≤ r)
    (prices : Stored a s 22 (COO.flatten p)) (price : get s 56 = .inr c) :
    let d := dualPrice S p c
    let Z := ((G.discount S r hr).sweep u v d (r*G.cut S-b)).1
    ∃ t, ExecWithin w rejectTrade s t (rejectTime G) ∧ Band a s t 58 58 22 ∧
      Stored a t 25 (COO.flatten (indicator Z)) := by
  intro d Z
  obtain ⟨m,run,e,out,flow⟩ := dualFlow_spec h hr prices price
  have g := h.keep (e.band 51 58) le_rfl (by decide)
  obtain ⟨z,pass,err,k⟩ := discrepancy_spec g flow g.due
  have a₁ := g.keep (k.band 51 58) le_rfl (by decide)
  obtain ⟨o,neg,keys,l⟩ := rescale_spec a₁.ready a₁.vertices a₁.minus (k.vector out (by decide))
  rw [neg_one_smul] at keys
  have a₂ := a₁.write l (by decide)
  obtain ⟨t,scan,fr,res⟩ := Workspace.sweep_spec (k := 25) a₂.ready a₂.vertices
    keys (l.vector err (by decide)) (by decide) (by decide) (by decide) h.roomV
  have prev := (e.trans (k.shrink (by decide))).thenWrite l le_rfl
  refine ⟨t,(run.seq (pass.seq (neg.seq scan))).mono ?_,
    (prev.band _ _).trans (fr.relax le_rfl le_rfl (by decide)),res⟩
  simp only [rejectTime,dualTime,discrepancyTime,sweepTime,Tournament.cutTime,Tournament.sort_bound]
  omega

end GraphAlgorithms.Congestion.Network.Balance

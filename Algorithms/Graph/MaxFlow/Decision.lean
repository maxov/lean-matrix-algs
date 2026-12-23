import Algorithms.Matrix.Workspace.Copy
import Algorithms.Graph.MaxFlow.Theory.Deferred
import Algorithms.Graph.FairFlow.Dual
import Algorithms.Matrix.Workspace.Arithmetic

/-! The threshold decision reuses the price and response of the balance
solver. Rejecting replaces the upper cut with a signed prefix sweep.
Accepting stores the uncorrected primal vector in capacity units. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Decision
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order Balance
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {s t : V} {q l r ε K : ℝ}
  {T a w i : ℕ} {m : Machine} {f x : E → ℝ} {p : V → ℝ} {y : I × Bool → ℝ}
  {S : Finset V}
local notation "N" => Fintype.card V
local notation "R" => Fintype.card E

def assess : Workspace.Program :=
  .seq respond <| .seq (Balance.discrepancy 59) (Workspace.inner 34 22 24 58)

def assessTime (G : Network V E) (C : I → Finset V) :=
  responseTime G C + (discrepancyTime G + (9*Fintype.card V+9))

theorem assess_spec (h : Inputs G C T w a m)
    (term : Stored a m 16 (COO.flatten (Network.pair s t 1)))
    (atQ : get m 59 = .inr q) (dual : Stored a m 20 (signedVector y)) :
    let p := G.prices C y
    ∃ d, ExecWithin w assess m d (assessTime G C) ∧ Band a m d 58 58 22 ∧
      Stored a d 22 (COO.flatten p) ∧
      Stored a d 24 (COO.flatten (G.net (G.downhill p) - Network.pair s t q)) ∧
      get d 58 = .inr (surplus G s t q p) := by
  intro p
  obtain ⟨o,run,prices,flow,f⟩ := respond_spec h dual
  have first := h.before f (by decide)
  obtain ⟨e,go,err,g⟩ := netDiff_spec first (by decide) (f.vector term (by decide))
    flow ((congrFun f.regs _).trans atQ)
  have frame := f.trans (g.shrink (by decide))
  have core := h.before frame (by decide)
  have keep := g.vector prices (by decide)
  obtain ⟨d,dot,regs,mem⟩ := inner_spec core.ready core.vertices keep err 58
  rw [COO.dot_flatten] at dot
  have last := ((unchanged (a := a) regs mem 25).band 58 58).set le_rfl le_rfl
    (surplus G s t q p)
  refine ⟨_,(run.seq (go.seq dot)).mono ?_,(frame.band _ _).trans
    (last.relax le_rfl le_rfl (by decide)),last.vector keep (by decide),
    last.vector err (by decide),get_put ..⟩
  unfold assessTime
  omega

def rejectStep : Workspace.Program :=
  .seq (rescale 34 43 22) <| .seq (Workspace.sweep 34 22 24 25) <|
  .seq (duplicate 34 25 17) (addTo 57 59 37)

def rejectTime (n : ℕ) := 15*n+15+sweepTime n

theorem reject_spec (h : Inputs G C T w a m) (room : 4*N+1 ≤ a)
    (minus : get m 43 = .inr (-1)) (atQ : get m 59 = .inr q)
    (prices : Stored a m 22 (COO.flatten p))
    (err : Stored a m 24 (COO.flatten (G.net (G.downhill p) - Network.pair s t q)))
    (saved : Stored a m 19 (COO.flatten f)) :
    ∃ d, ExecWithin w rejectStep m d (rejectTime N) ∧ Band a m d 57 58 17 ∧
      Stored a d 17 (COO.flatten (indicator (G.sweep s t p q).1)) ∧
      Stored a d 19 (COO.flatten f) ∧ get d 57 = .inr q := by
  obtain ⟨o,neg,keys,g⟩ := rescale_spec h.ready h.vertices minus prices
  rw [neg_one_smul] at keys
  have h₁ := h.before (g.before le_rfl) (by decide)
  obtain ⟨e,scan,fr,cut⟩ := Workspace.sweep_spec (k := 25) h₁.ready h₁.vertices
    keys (g.vector err (by decide)) (by decide) (by decide) (by decide) room
  have prev := ((g.before le_rfl).band 58 58).trans (fr.relax le_rfl le_rfl (by decide))
  have h₂ := h.band prev (by decide) (by decide)
  obtain ⟨v,copy,out,k⟩ := duplicate_spec h₂.ready h₂.vertices cut 17
  have raw := k.vector (prev.vector saved (by decide)) (by decide)
  have last := (prev.relax (by decide : (57 : Workspace.Slot) ≤ 58) le_rfl
    (by decide : (17 : Page) ≤ 22)).write k le_rfl
  have add := addTo_spec w 57 ((last.upper _ (by decide)).trans atQ)
    ((last.regs _ (by decide)).trans h.zero)
  rw [add_zero] at add
  refine ⟨_,(neg.seq (scan.seq (copy.seq add.within))).mono ?_,
    last.set le_rfl (by decide) q,out.put_field _ _,raw.put_field _ _,get_put ..⟩
  unfold rejectTime
  omega

def acceptStep : Workspace.Program :=
  .seq (zip 35 38 37 21 4 19 scaledProduct) (addTo 56 59 37)

theorem accept_spec (h : Inputs G C T w a m) (atQ : get m 59 = .inr q)
    (primal : Stored a m 21 (COO.flatten x)) :
    ∃ d, ExecWithin w acceptStep m d (11+11*R) ∧ Band a m d 56 56 19 ∧
      Stored a d 19 (COO.flatten (flow G x)) ∧ get d 56 = .inr q := by
  obtain ⟨e,pass,ans,f⟩ := zip_spec (k := 19) (v := COO.flatten (flow G x))
    (scaledProduct_spec 1 _) h.ready h.edges primal h.capacities h.one h.zero
    (by funext j; simp [COO.flatten,flow])
  have reg := f.regs
  have add := addTo_spec w 56 ((congrFun reg _).trans atQ) ((congrFun reg _).trans h.zero)
  rw [add_zero] at add
  exact ⟨_,(pass.seq add.within).mono (by omega),
    ((f.before le_rfl).band 56 56).set le_rfl le_rfl q,ans.put_field _ _,get_put ..⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Decision

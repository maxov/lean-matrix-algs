import Algorithms.Matrix.Workspace.Arithmetic
import Algorithms.Graph.FairFlow.ProbeLoop

/-! Prepare the crossing coefficients and the signed threshold from the resident cut. The same code handles the final probe and the refinement stages. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}


def prepare : Workspace.Program :=
  .seq (applyOp 35 34 2 17 18 Edges.incidence.code) <|
  .seq (zip 35 47 37 18 18 19 scaledProduct) <|
  .seq (zip 35 42 37 19 4 19 scaledProduct) <|
  .seq (total 35 19 50) <| .seq (mulTo 50 41 50) (subTo 50 50 48)

theorem prepare_spec (h : Request G C T w a u v S r b s) :
    ∃ t, ExecWithin w prepare s t (prepareTime G) ∧
      Market G C T w a u v S r b t ∧ Band a s t 50 50 18 := by
  obtain ⟨m,run,x,e⟩ := gradient_spec (k := 18)
    h.ready h.edges h.vertices h.net h.cutAt h.capacities.size (by decide) (by decide)
  change Stored a m 18 (COO.flatten (G.cross S)) at x
  have k := h.keep ((e.before le_rfl).band 50 50) le_rfl le_rfl
  obtain ⟨z,pass,prod,l⟩ := zip_spec (k := 19) (scaledProduct_spec r _)
    k.ready k.edges x x k.rateR k.zero rfl
  have g := k.keep ((l.before le_rfl).band 50 50) le_rfl (by decide)
  obtain ⟨d,scale,sw,o⟩ := zip_spec (k := 19) (v := COO.flatten (G.swing S r))
    (scaledProduct_spec 2 _) g.ready g.edges prod g.capacities g.two g.zero (by
      funext i
      unfold COO.flatten
      rcases G.cross_cases S ((Fintype.equivFin E).symm i) with eq|eq|eq <;>
        norm_num [swing,eq] <;> ring)
  have rest := (l.before le_rfl).thenWrite o le_rfl
  have prev := (e.before le_rfl).trans (rest.shrink (by decide))
  have a₁ := h.keep (prev.band 50 50) le_rfl le_rfl
  obtain ⟨y,sum,regs,mem⟩ := total_spec a₁.ready a₁.edges sw 50
  rw [COO.sum_flatten,show (∑ i, G.swing S r i) = 2*r*G.cut S by
    simp only [swing,cut,Finset.mul_sum]] at sum
  have f := ((unchanged (a := a) regs mem 20).band 50 50).set le_rfl le_rfl (2*r*G.cut S)
  have mul := mulTo_spec w 50 ((f.regs _ (by decide)).trans a₁.half) (get_put y 50 (2*r*G.cut S))
  rw [show (1:ℝ)/2*(2*r*G.cut S) = r*G.cut S by ring] at mul
  have f' := f.set le_rfl le_rfl (r*G.cut S)
  have sub := subTo_spec w 50 (get_put _ 50 (r*G.cut S)) ((f'.regs _ (by decide)).trans a₁.budget)
  have last := f'.set le_rfl le_rfl (r*G.cut S-b)
  have frame := (prev.band _ _).trans (last.relax le_rfl le_rfl (by decide))
  refine ⟨_,(run.seq (pass.seq (scale.seq (sum.seq (mul.within.seq sub.within))))).mono ?_,
    ⟨h.keep frame le_rfl le_rfl,last.vector (rest.vector x (by decide)) (by decide),
      last.vector sw (by decide),get_put ..⟩,frame⟩
  rw [prepareTime]
  omega

def probeGame : Workspace.Program := .seq prepare playProbe

def probeSpace (G : Network V E) (C : I → Finset V) (a : ℕ) :=
  prepareTime G + playSpace G C a

theorem probeGame_spec (h : Request G C T w a u v S r b s) (hr : 0 ≤ r) (hb : 0 < b) :
    ∃ t, Clock.Checked w probeGame s t (probeTime G C T) (probeSpace G C a) ∧
      Band a s t 50 60 18 ∧ (∀ j : Slot, 50 < j → j < 55 → get t j = get s j) ∧
        Market G C T w a u v S r b t ∧ outcome a t (G.probe C u v S r b hr T) := by
  obtain ⟨m,prep,k,e⟩ := prepare_spec h
  obtain ⟨t,run,l,res⟩ := playProbe_spec k hr hb
  exact ⟨t,run.prepend prep,(e.relax le_rfl (by decide) le_rfl).trans
    (l.relax (by decide) le_rfl (by decide)),fun j lo hi => (l.regs j hi).trans (e.upper j lo),
    k.keep l (by decide) le_rfl,res⟩

end GraphAlgorithms.Congestion.Network.Balance

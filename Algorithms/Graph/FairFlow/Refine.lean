import Algorithms.Graph.FairFlow.Theory.SolverCost
import Algorithms.Matrix.Workspace.Copy
import Algorithms.Graph.FairFlow.Stage

/-! Update the mask only on an improving cut. Multiply the allowance by three quarters in both branches. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

open RAMLib.Registers RAMLib.Algebraic

def replaceCut : Workspace.Program :=
  .branch (.test .lt ![saved 24 37,saved 24 59]) (duplicate 34 25 17) .skip

theorem replaceCut_spec {reply : Finset V ⊕ (E → ℝ)} (h : Stage G C T w a u v S δ i s)
    (res : outcome a s reply) :
    ∃ t, ExecWithin w replaceCut s t (changeTime V) ∧ Changed a s t 17 ∧
      Stored a t 17 (COO.flatten (indicator (reply.elim id (fun _ => S)))) := by
  cases reply with
  | inl Z =>
    obtain ⟨flag,cut⟩ := res
    have test := lt_eval (s := s) (a := saved 24 37) (b := saved 24 59) (x := 0) (y := 1)
      w h.zero flag
    obtain ⟨t,run,out,e⟩ := duplicate_spec h.ready h.vertices cut 17
    exact ⟨t,(Cslib.Program.ExecWithin.branch_pos (test.trans (by simp)) run).mono
      (by unfold changeTime; omega),e,out⟩
  | inr f =>
    have test := lt_eval (s := s) (a := saved 24 37) (b := saved 24 59) (x := 0) (y := 0)
      w h.zero res.1
    exact ⟨s,⟨2,by unfold changeTime; omega,.branch_neg (n := 0)
      (test.trans (by simp)) .skip⟩,⟨rfl,fun _ _ => rfl⟩,h.cutAt⟩

def refineStep : Workspace.Program :=
  .seq (ask 63 53) (.seq replaceCut (mulTo 52 54 52))

def refineStepSpace (G : Network V E) (C : I → Finset V) (a : ℕ) :=
  (6+probeSpace G C a)+(changeTime V+1)

theorem refineStep_spec
    (h : Stage G C T w a u v (G.refineCut C u v T δ i) δ i s)
    (vol : 0 < ∑ e, G.cap e) (idx : get s 63 = .inr (i : ℝ)) :
    ∃ t, Clock.Checked w refineStep s t (refineStepTime G C T) (refineStepSpace G C a) ∧
      Stage G C T w a u v (G.refineCut C u v T δ (i+1)) δ (i+1) t ∧ Band a s t 47 60 17 := by
  obtain ⟨m,run,fr,k,_,res⟩ := ask_spec h idx h.quarter (by decide)
    (by unfold allowance; positivity)
  rw [show G.allowance i*(1/4) = G.allowance i/4 by ring] at res
  obtain ⟨d,pass,e,cut⟩ := replaceCut_spec k res
  have mul := mulTo_spec w 52 ((congrFun e.regs _).trans k.ratio) ((congrFun e.regs _).trans k.amount)
  rw [show 3/4*G.allowance i = G.allowance (i+1) by unfold allowance; rw [pow_succ]; ring] at mul
  have l := ((e.before le_rfl).band 52 52).set le_rfl le_rfl (G.allowance (i+1))
  refine ⟨_,run.appendWithin (pass.seq mul.within),?_,
    (fr.relax le_rfl le_rfl (by decide)).trans (l.relax (by decide) (by decide) le_rfl)⟩
  rw [refineCut]
  exact ⟨k.toInputs.band l (by decide) (by decide),
    (l.regs _ (by decide)).trans k.half,(l.regs _ (by decide)).trans k.two,
    (l.regs _ (by decide)).trans k.minus,(l.regs _ (by decide)).trans k.minusTwo,
    (l.regs _ (by decide)).trans k.dec,get_put ..,(l.upper _ (by decide)).trans k.quarter,
    (l.upper _ (by decide)).trans k.ratio,l.vector k.pairAt (by decide),
    cut.put_field _ _,k.size,k.roomV⟩

end GraphAlgorithms.Congestion.Network.Balance

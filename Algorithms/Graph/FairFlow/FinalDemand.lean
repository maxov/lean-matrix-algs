import Algorithms.Graph.FairFlow.Repair
import Algorithms.Graph.FairFlow.Series

/-! Materialize the flow from the final outcome and save it across correction. The mathematical fallback on a cut is the zero flow. -/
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

def readFlow : Workspace.Program :=
  .branch (.test .lt ![saved 24 37,saved 24 59]) (fill 35 37 23) (duplicate 35 21 23)

theorem readFlow_spec {reply : Finset V ⊕ (E → ℝ)} (h : Inputs G C T w a s)
    (res : outcome a s reply) :
    ∃ t, ExecWithin w readFlow s t (9+7*Fintype.card E) ∧ Changed a s t 23 ∧
      Stored a t 23 (COO.flatten (reply.elim (fun _ => 0) id)) := by
  cases reply with
  | inl Z =>
    have test := lt_eval (s := s) (a := saved 24 37) (b := saved 24 59) (x := 0) (y := 1)
      w h.zero res.1
    obtain ⟨t,run,out,e⟩ := fill_spec h.ready h.edges h.zero h.capacities.size 23
    exact ⟨t,(Cslib.Program.ExecWithin.branch_pos (test.trans (by simp)) run).mono
      (by omega),e,out⟩
  | inr f =>
    have test := lt_eval (s := s) (a := saved 24 37) (b := saved 24 59) (x := 0) (y := 0)
      w h.zero res.1
    obtain ⟨t,run,out,e⟩ := duplicate_spec h.ready h.edges res.2 23
    exact ⟨t,(Cslib.Program.ExecWithin.branch_neg (test.trans (by simp)) run).mono
      (by omega),e,out⟩

def finalDemand : Workspace.Program :=
  .seq readFlow <| .seq (inner 35 18 23 55) <| .seq (discrepancy 55) <|
    .seq (duplicate 35 23 19) (duplicate 34 24 5)

theorem finalDemand_spec {reply : Finset V ⊕ (E → ℝ)} (h : Market G C T w a u v S r b s)
    (res : outcome a s reply) :
    let f := reply.elim (fun _ => 0) id
    ∃ t, ExecWithin w finalDemand s t (demandTime G) ∧
      Inputs G C T w a t ∧ Stored a t 19 (COO.flatten f) ∧
      Stored a t 5 (COO.flatten (G.imbalance u v S f)) ∧
      Band a s t 55 55 5 ∧ PageRange a s t 55 9 19 := by
  intro f
  obtain ⟨m,run,e,flow⟩ := readFlow_spec h.toInputs res
  have k := h.write e (by decide)
  obtain ⟨z,dotRun,regs,mem⟩ := inner_spec k.ready k.edges k.crossAt flow 55
  rw [COO.dot_flatten] at dotRun
  have l := ((unchanged (a := a) regs mem 24).band 55 55).set le_rfl le_rfl (G.sent S f)
  obtain ⟨o,prod,err,j⟩ := discrepancy_spec (k.keep l (by decide) (by decide))
    (l.vector flow (by decide)) (get_put ..)
  have fr := l.trans (j.band _ _)
  have q := k.keep fr (by decide) (by decide)
  obtain ⟨d,save,out,x⟩ := duplicate_spec q.ready q.edges (fr.vector flow (by decide)) 19
  have y := q.toInputs.before (x.before le_rfl) (by decide)
  obtain ⟨t,pass,demand,g⟩ := duplicate_spec y.ready y.vertices (x.vector err (by decide)) 5
  have prev := (((e.before (by decide : (19:Page) ≤ 23)).band 55 55).trans
    (fr.relax le_rfl le_rfl (by decide))).write x le_rfl
  refine ⟨_,(run.seq (dotRun.seq (prod.seq (save.seq pass)))).mono ?_,y.before (g.before le_rfl)
    le_rfl,g.vector out (by decide),demand,(prev.relax le_rfl le_rfl (by decide)).write g le_rfl,
    (prev.toReserved.window 9 le_rfl).write g (by decide)⟩
  unfold demandTime discrepancyTime
  omega

end GraphAlgorithms.Congestion.Network.Balance

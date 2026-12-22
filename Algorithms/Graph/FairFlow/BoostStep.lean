import Algorithms.Graph.FairFlow.Theory.RepairCost
import Algorithms.Matrix.Workspace.Linear
import Algorithms.Graph.FairFlow.ForestProgram

/-! Accumulate the current answer before halving its multiplier. Overwrite the demand with twice the residual. All iterations use the same pages. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {L : ℕ} {c κ : ℝ}

structure Factors (G : Network V E) (a L : ℕ) (c : ℝ) (s : Machine) : Prop where
  half : get s 41 = .inr (1/2)
  twice : get s 42 = .inr 2
  scale : get s 60 = .inr c
  limit : get s 61 = .inr (L : ℝ)
  forest : ForestScan.Source G a s

omit [DecidableEq V] in
theorem Factors.reserve (h : Factors G a L c s) (e : Reserved a s t 63 20) : Factors G a L c t :=
  ⟨(e.regs _ (by decide)).trans h.half,(e.regs _ (by decide)).trans h.twice,
   (e.regs _ (by decide)).trans h.scale,(e.regs _ (by decide)).trans h.limit,
   h.forest.reserve e⟩

omit [DecidableEq V] in
theorem Factors.update {j : Page} (h : Factors G a L c s) (e : Changed a s t j) (ne : j < 9 ∨ 16 ≤ j) :
    Factors G a L c t :=
  ⟨(congrFun e.regs _).trans h.half,(congrFun e.regs _).trans h.twice,
   (congrFun e.regs _).trans h.scale,(congrFun e.regs _).trans h.limit,
   h.forest.update e ne⟩

omit [DecidableEq V] in
theorem Factors.tick (h : Factors G a L c s) (v : ℝ) : Factors G a L c (put s 62 v) :=
  ⟨(get_other _ _ (by decide)).trans h.half,(get_other _ _ (by decide)).trans h.twice,
   (get_other _ _ (by decide)).trans h.scale,(get_other _ _ (by decide)).trans h.limit,
   h.forest.put (by decide) _⟩

omit [DecidableEq V] in
theorem Factors.reset (h : Factors G a L c s) (v : ℝ) : Factors G a L v (put s 60 v) :=
  ⟨(get_other _ _ (by decide)).trans h.half,(get_other _ _ (by decide)).trans h.twice,
   get_put ..,(get_other _ _ (by decide)).trans h.limit,
   h.forest.put (by decide) _⟩

open Registers RAMLib.Algebraic

def halve : Workspace.Program :=
  .op (.alu .mul (saved 24 (60:Slot)) ![saved 24 (60:Slot),saved 24 (41:Slot)])

def improve : Workspace.Program :=
  .seq solve <| .seq (applyOp 34 35 2 21 22 Edges.transpose.code) <|
  .seq (zip 34 42 37 5 22 5 scaledDiff) <| .seq (addScaled 35 60 6 21) halve


theorem improve_spec (h : Inputs G C T w a s) (k : Factors G a L c s)
    (demand : Stored a s 5 (COO.flatten d)) (acc : Stored a s 6 (COO.flatten g)) :
    let f := G.onePass C T d
    ∃ t, Clock.Checked w improve s t (time G C T+extra G) (space G C a+extra G) ∧
      Inputs G C T w a t ∧ Factors G a L (c*(1/2)) t ∧
      Stored a t 5 (COO.flatten (fun v => 2*(d-G.net f) v)) ∧
      Stored a t 6 (COO.flatten (g+c • f)) ∧ get t 62 = get s 62 ∧ PageRange a s t 60 16 20 ∧
      ∀ l, 64+32*a ≤ l → t.mem l = s.mem l := by
  intro f
  obtain ⟨u,run,h₁,d₁,flow,e⟩ := solve_spec h demand
  obtain ⟨v,prod,out,b⟩ := net_spec (k := 22)
    h₁.ready h₁.vertices h₁.edges h₁.net flow h.vsize (by decide) (by decide)
  have h₂ := h₁.before (b.before le_rfl) (by decide)
  have fr := e.write b (by decide)
  have k₂ := k.reserve fr
  obtain ⟨x,pass,res,l⟩ := zip_spec (k := 5) (v := COO.flatten (fun v => 2*(d-G.net f) v))
    (scaledDiff_spec 2 _) h₂.ready h₂.vertices (b.vector d₁ (by decide)) out k₂.twice h₂.zero rfl
  have k₃ := k₂.update l (by decide)
  have h₃ := h₂.before (l.before le_rfl) (by decide)
  obtain ⟨y,add,answer,j⟩ := addScaled_spec h₃.ready h₃.edges k₃.scale
    (l.vector (fr.vector acc (by decide)) (by decide))
    (l.vector (b.vector flow (by decide)) (by decide))
  have k₄ := k₃.update j (by decide)
  have last : Exec w halve y (put y 60 (c*(1/2))) 1 :=
    exec_mul (s := y) (dst := saved 24 (60:Slot)) (a := saved 24 (60:Slot))
      (b := saved 24 (41:Slot)) (x := c) (y := 1/2) k₄.scale k₄.half
  have frame := ((fr.shrink le_rfl (by decide : (5:Page) ≤ 20)).write l le_rfl).write j (by decide)
  refine ⟨_,run.appendWithin ((prod.seq (pass.seq (add.seq last.within))).mono ?_),
    (h₃.before (j.before le_rfl) (by decide)).put_field (by decide) _,
    k₄.reset _,(j.vector res (by decide)).put_field _ _,answer.put_field _ _,
    (get_other _ _ (by decide)).trans (frame.regs _ (by decide)),
    (((fr.window 16 (by decide : (60:Slot) ≤ 63)).write l (by decide)).write j (by decide)).set
      le_rfl _,frame.high⟩
  unfold extra
  omega

end GraphAlgorithms.Congestion.Network.Balance

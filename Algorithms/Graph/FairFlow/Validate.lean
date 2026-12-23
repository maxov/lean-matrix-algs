import Algorithms.Graph.FairFlow.ValidateEdges

/-! Verify terminal separation and conservation, then return a single acceptance bit. The check also works for arbitrary candidates on a failed random trial. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}


open RAMLib.Registers RAMLib.Algebraic
variable {c : ℝ}

def vertexCheck : Workspace.Program :=
  .seq (inner 34 17 16 57) <| .seq (inner 35 18 19 58) <|
    .seq (discrepancy 58 19) (inner 34 24 24 58)

theorem vertexCheck_spec (h : Inputs G C T w a s) (ans : Answer G a u v S f s) :
    ∃ t, ExecWithin w vertexCheck s t (62+33*Fintype.card V+32*Fintype.card E) ∧
      Band a s t 57 58 20 ∧ get t 57 = .inr (polarity u v S) ∧
      get t 58 = .inr (G.massError u v S f) := by
  obtain ⟨m,check,regs,mem⟩ := inner_spec h.ready h.vertices ans.cutAt ans.pairAt 57
  rw [COO.dot_flatten,pair_price,mul_one] at check
  have e := ((unchanged (a := a) regs mem 20).band 57 57).set le_rfl le_rfl (polarity u v S)
  have k := h.band e (by decide) (by decide)
  obtain ⟨z,read,rg,mm⟩ := inner_spec k.ready k.edges (ans.keep e).crossAt (ans.keep e).flow 58
  rw [COO.dot_flatten] at read
  have l := ((unchanged (a := a) rg mm 20).band 58 58).set le_rfl le_rfl (G.sent S f)
  have g := k.band l (by decide) (by decide)
  have v₁ := (ans.keep e).keep l
  obtain ⟨d,prod,out,fr⟩ := netDiff_spec g (by decide) v₁.pairAt v₁.flow (get_put ..)
  have r := g.before fr (by decide)
  obtain ⟨t,pass,reg,last⟩ := inner_spec r.ready r.vertices out out 58
  rw [COO.dot_flatten] at pass
  have rest := (l.trans ((fr.shrink (by decide)).band 58 58)).trans
    (((unchanged (a := a) reg last 20).band 58 58).set le_rfl le_rfl (G.massError u v S f))
  exact ⟨_,(check.seq (read.seq (prod.seq pass))).mono (by unfold discrepancyTime; omega),
    (e.relax le_rfl (by decide) le_rfl).trans (rest.relax (by decide) le_rfl le_rfl),
    (rest.regs _ (by decide)).trans (get_put ..),get_put ..⟩

def scoreAnswer : Workspace.Program :=
  .seq (subTo 59 38 57) <| .seq (addTo 59 59 55) <|
    .seq (addTo 59 59 56) (addTo 59 59 58)

theorem scoreAnswer_spec {penalty : ℝ} (one : get s 38 = .inr 1)
    (load : get s 55 = .inr (G.loadError f)) (cross : get s 56 = .inr (penalty))
    (sep : get s 57 = .inr (polarity u v S)) (mass : get s 58 = .inr (G.massError u v S f)) :
    ∃ t, Exec w scoreAnswer s t 4 ∧ Band a s t 59 59 20 ∧
      get t 59 = .inr (G.scoreWith u v S f penalty) := by
  have a₁ := subTo_spec w 59 one sep
  have e := ((Before.refl (a := a) s 20).band 59 59).set le_rfl le_rfl (1-polarity u v S)
  have a₂ := addTo_spec w 59 (get_put ..) ((e.regs _ (by decide)).trans load)
  have l := e.set le_rfl le_rfl (1-polarity u v S+G.loadError f)
  have a₃ := addTo_spec w 59 (get_put ..) ((l.regs _ (by decide)).trans cross)
  have k := l.set le_rfl le_rfl (1-polarity u v S+G.loadError f+penalty)
  have a₄ := addTo_spec w 59 (get_put ..) ((k.regs _ (by decide)).trans mass)
  exact ⟨_,a₁.seq (a₂.seq (a₃.seq a₄)),k.set le_rfl le_rfl _,get_put ..⟩

def validateWith (check : Workspace.Program) : Workspace.Program :=
  .seq check <| .seq vertexCheck <| .seq scoreAnswer
    (.branch (.test .eq ![saved 24 59,saved 24 37]) (moveTo 59 38) (moveTo 59 37))

theorem validateWith_spec {check : Workspace.Program} {penalty : ℝ} {ok : Bool}
    (h : Inputs G C T w a s) (ans : Answer G a u v S f s)
    (criterion : G.scoreWith u v S f penalty = 0 ↔ ok = true)
    (testEdges : ∃ t, ExecWithin w check s t (42+47*Fintype.card E) ∧ Band a s t 55 56 20 ∧
      get t 55 = .inr (G.loadError f) ∧ get t 56 = .inr penalty) :
    ∃ t, ExecWithin w (validateWith check) s t (validationTime G) ∧
      Band a s t 55 59 20 ∧ get t 59 = .inr (if ok then 1 else 0) := by
  obtain ⟨m,edges,e,load,cross⟩ := testEdges
  obtain ⟨z,verts,l,sep,mass⟩ := vertexCheck_spec (h.band e (by decide) (by decide)) (ans.keep e)
  have fr := (e.relax le_rfl (by decide : (56:Slot) ≤ 58) le_rfl).trans
    (l.relax (by decide) le_rfl le_rfl)
  obtain ⟨d,score,k,val⟩ := scoreAnswer_spec (a := a) (w := w) ((fr.regs _ (by decide)).trans h.one)
    ((l.regs _ (by decide)).trans load) ((l.regs _ (by decide)).trans cross) sep mass
  have prev := (fr.relax le_rfl (by decide) le_rfl).trans (k.relax (by decide) le_rfl le_rfl)
  have test := eq_eval (s := d) (a := saved 24 59) (b := saved 24 37)
    (x := G.scoreWith u v S f penalty) (y := 0) w val ((prev.regs _ (by decide)).trans h.zero)
  by_cases yesBit : ok = true
  · have yes := test.trans (show some (decide (G.scoreWith u v S f penalty = 0)) = some true by
      simp [criterion,yesBit])
    have run := moveTo_spec w 59 ((prev.regs _ (by decide)).trans h.one)
    rw [ite_eq_left yesBit]
    exact ⟨_,(edges.seq (verts.seq (score.within.seq
      (Cslib.Program.ExecWithin.branch_pos yes run.within)))).mono (by unfold validationTime; omega),
      prev.set (by decide) le_rfl _,get_put ..⟩
  have no := test.trans (show some (decide (G.scoreWith u v S f penalty = 0)) = some false by
    simp [criterion,yesBit])
  have run := moveTo_spec w 59 ((prev.regs _ (by decide)).trans h.zero)
  rw [ite_eq_right yesBit]
  exact ⟨_,(edges.seq (verts.seq (score.within.seq
    (Cslib.Program.ExecWithin.branch_neg no run.within)))).mono (by unfold validationTime; omega),
    prev.set (by decide) le_rfl _,get_put ..⟩

def validate := validateWith edgeCheck

theorem validate_spec (h : Inputs G C T w a s) (ans : Answer G a u v S f s)
    (factor : get s 44 = .inr c) :
    ∃ t, ExecWithin w validate s t (validationTime G) ∧
      Band a s t 55 59 20 ∧ get t 59 = .inr (if G.accepts u v c S f then 1 else 0) := by
  exact validateWith_spec h ans (G.validationScore_zero u v c S f) (edgeCheck_spec h ans factor)

end GraphAlgorithms.Congestion.Network.Balance

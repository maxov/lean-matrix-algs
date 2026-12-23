import Algorithms.Graph.MaxFlow.Theory.Certificate
import Algorithms.Graph.MaxFlow.Seed

/-! Check the aggregate cut inequality, the edge capacities and conservation
before returning a success flag. This check makes no assumption about the
sampled hierarchy. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search
open MatrixAlgorithms MatrixAlgorithms.Workspace Balance LevelOrder
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {s t : V} {ε : ℝ}
  {T w a : ℕ} {x : Machine} {S : Finset V} {f : E → ℝ}
local notation "R" => Fintype.card E

def gap : Workspace.Program :=
  .seq (capacity 56) <| .seq (inner 35 18 19 55) <|
  .seq (mulTo 55 44 55) <| .seq (subTo 56 56 55) (maxTo 56 56 37)

theorem gap_spec (h : Inputs G C T w a x) (ans : Answer G a s t S f x)
    (factor : get x 44 = .inr (1+ε)) :
    ∃ y, ExecWithin w gap x y (25+19*R) ∧ Band a x y 55 56 20 ∧
      get y 56 = .inr (penalty G ε S f) := by
  obtain ⟨m,read,g,cut⟩ := capacity_spec h ans.crossAt 56
  have hm := h.band g (by decide) (by decide)
  obtain ⟨d,scan,reg,mem⟩ := inner_spec hm.ready hm.edges (ans.keep g).crossAt (ans.keep g).flow 55
  rw [COO.dot_flatten] at scan
  have fr := (g.relax (by decide : (55:Workspace.Slot) ≤ 56) le_rfl le_rfl).trans
    (((unchanged reg mem 20).band 55 56).set le_rfl (by decide) (G.sent S f))
  have mul := mulTo_spec w 55 ((fr.regs _ (by decide)).trans factor) (get_put ..)
  have k := fr.set le_rfl (by decide) ((1+ε)*G.sent S f)
  have v : get (Workspace.put (Workspace.put d 55 (G.sent S f)) 55 ((1+ε)*G.sent S f)) 56 =
      .inr (G.cut S) := (get_other _ _ (by decide)).trans ((get_other _ _ (by decide)).trans
    ((congrFun reg _).trans cut))
  have sub := subTo_spec w 56 v (get_put ..)
  have l := k.set (by decide) le_rfl (G.cut S-(1+ε)*G.sent S f)
  have clip := maxTo_spec w 56 (get_put ..) ((l.regs _ (by decide)).trans h.zero)
  exact ⟨_,(read.seq (scan.seq (mul.within.seq (sub.within.seq clip)))).mono (by omega),
    l.set (by decide) le_rfl _,get_put ..⟩

def checks : Workspace.Program := .seq gap (reducePairs 35 37 37 19 4 absOver 55)

def verify := validateWith checks

theorem verify_spec (h : Inputs G C T w a x) (ans : Answer G a s t S f x)
    (factor : get x 44 = .inr (1+ε)) :
    ∃ y, ExecWithin w verify x y (validationTime G) ∧
      Band a x y 55 59 20 ∧ get y 59 = .inr (if valid G s t ε S f then 1 else 0) := by
  apply validateWith_spec (penalty := penalty G ε S f) h ans (by rw [valid,decide_eq_true_eq])
  obtain ⟨m,run,g,delta⟩ := gap_spec h ans factor
  have hm := h.band g (by decide) (by decide)
  obtain ⟨d,load,reg,mem⟩ := reducePairs_spec (absOver_spec _) hm.ready hm.edges
    (ans.keep g).flow hm.capacities hm.zero hm.zero 55
  rw [show (∑ i, max (|COO.flatten f i|-COO.flatten G.cap i) 0) = G.loadError f from
    COO.sum_flatten (fun e => max (|f e|-G.cap e) 0)] at load
  exact ⟨_,(run.seq load).mono (by omega),g.trans (((unchanged reg mem 20).band 55 56).set
    le_rfl (by decide) _),get_put ..,(get_other _ _ (by decide)).trans
      ((congrFun reg _).trans delta)⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Search

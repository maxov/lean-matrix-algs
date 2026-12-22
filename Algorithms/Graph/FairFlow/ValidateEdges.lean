import Algorithms.Graph.FairFlow.Theory.Validation
import Algorithms.Matrix.Workspace.Excess
import Algorithms.Graph.FairFlow.Core

/-! Check both the capacity limit and the oriented crossing inequality on every edge, including loops and parallel edges. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}


variable {c : ℝ}

theorem Answer.keep {l k : Slot} (ans : Answer G a u v S f s) (e : Band a s t l k 20) :
    Answer G a u v S f t :=
  ⟨e.vector ans.pairAt (by decide),e.vector ans.cutAt (by decide),
    e.vector ans.crossAt (by decide),e.vector ans.flow (by decide)⟩

def edgeCheck : Workspace.Program :=
  .seq (reducePairs 35 37 37 19 4 absOver 55) <|
  .seq (zip 35 37 37 4 18 20 replaceOnZero) <|
  .seq (zip 35 44 37 18 19 21 scaledProduct) (reducePairs 35 37 37 20 21 over 56)

theorem edgeCheck_spec (h : Inputs G C T w a s) (ans : Answer G a u v S f s)
    (factor : get s 44 = .inr c) :
    ∃ t, ExecWithin w edgeCheck s t (42+47*Fintype.card E) ∧ Band a s t 55 56 20 ∧
      get t 55 = .inr (G.loadError f) ∧ get t 56 = .inr (G.acrossError c S f) := by
  obtain ⟨m,check,regs,mem⟩ := reducePairs_spec (absOver_spec _) h.ready h.edges ans.flow
    h.capacities h.zero h.zero 55
  rw [show (∑ i, max (|COO.flatten f i|-COO.flatten G.cap i) 0) = G.loadError f from
    COO.sum_flatten (fun e => max (|f e|-G.cap e) 0)] at check
  have e := ((unchanged (a := a) regs mem 20).band 55 56).set le_rfl (by decide) (G.loadError f)
  have k := h.band e (by decide) (by decide)
  obtain ⟨d,run,left,l⟩ := zip_spec (k := 20)
    (v := COO.flatten (fun i => |G.cross S i| * G.cap i))
    (replaceOnZero_spec 0) k.ready k.edges k.capacities (ans.keep e).crossAt k.zero k.zero (by
      funext i
      unfold COO.flatten
      rcases G.cross_cases S ((Fintype.equivFin E).symm i) with eq|eq|eq <;> norm_num [eq])
  have z := e.write l le_rfl
  have g := h.band z (by decide) (by decide)
  obtain ⟨o,prod,right,q⟩ := zip_spec (k := 21)
    (v := COO.flatten (fun i => c*(G.cross S i*f i))) (scaledProduct_spec c _)
    g.ready g.edges (ans.keep z).crossAt (ans.keep z).flow
    ((z.regs _ (by decide)).trans factor) g.zero (by funext; simp [COO.flatten]; ring)
  have prev := z.write q (by decide)
  have y := h.band prev (by decide) (by decide)
  obtain ⟨t,scan,reg,mem⟩ := reducePairs_spec (over_spec _) y.ready y.edges
    (q.vector left (by decide)) right y.zero y.zero 56
  have eq : (∑ i, max (COO.flatten (fun j => |G.cross S j| * G.cap j) i -
      COO.flatten (fun j => c*(G.cross S j*f j)) i) 0) = G.acrossError c S f :=
    COO.sum_flatten (fun j => max (|G.cross S j| * G.cap j-c*(G.cross S j*f j)) 0)
  rw [eq] at scan
  exact ⟨_,(check.seq (run.seq (prod.seq scan))).mono (by omega),
    prev.trans (((unchanged reg mem 20).band 55 56).set (by decide) le_rfl _),
    (get_other _ _ (by decide)).trans ((congrFun reg _).trans ((congrFun q.regs _).trans
      ((congrFun l.regs _).trans (get_put ..)))),get_put ..⟩

end GraphAlgorithms.Congestion.Network.Balance

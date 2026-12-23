import Algorithms.Graph.Electrical.Theory.Load
import Applications.Cut.Uniform.Score.Theory.Basic

/-! The stopped walk on an indexed edge list. The graph's weights are the
jump rates. Capacities used to normalize currents are a separate vector. -/
namespace GraphAlgorithms
open MatrixAlgorithms (Vec)
open UniformCut Matrix UniformCut.CutCertificate
noncomputable section

variable {n m : ℕ} (G : Graph n m)

theorem _root_.GraphAlgorithms.Graph.divergence_eq (j : Vec m) :
    Current.divergence (List.finRange m) G.src G.dst j = G.incidenceᵀ *ᵥ j := by
  funext i
  simp only [Current.divergence, total_finRange, mulVec, dotProduct, Matrix.transpose_apply,
    Graph.incidence, of_apply, eq_comm]

/-- Both the sparse matrix-vector program and the walk use this Laplacian. -/
theorem _root_.GraphAlgorithms.Graph.lap_eq_rates (x : Vec n) :
    G.lap *ᵥ x =
      Rates.lap (List.finRange n) (Ground.adj (List.finRange m) G.src G.dst G.weight) x := by
  funext i
  rw [G.lap_apply, ← G.divergence_eq, Rates.lap,
    Network.adj_gradient _ _ _ _ _ _ (List.nodup_finRange _) List.mem_finRange]
  rfl

namespace Electrical

theorem resolvent :
    Voltages.Resolvent (List.finRange m) G.src G.dst G.weight (P G) := by
  apply (Network.column_iff (List.finRange n) _ _ _ _ _
    (List.nodup_finRange _) List.mem_finRange).mpr
  intro i v
  have h : (1 + G.lap) * P G = 1 := Matrix.mul_nonsing_inv _ (shift_unit G)
  rw [Matrix.add_mul, one_mul] at h
  rw [← G.lap_eq_rates]
  exact congrArg (fun M => M i v) h

/-- The first-event equations characterize the inverse, including when the
graph is disconnected or some jump rates vanish. -/
theorem resolvent_iff (Q : Fin n → Fin n → ℝ) :
    Voltages.Resolvent (List.finRange m) G.src G.dst G.weight Q ↔ Q = P G :=
  ⟨fun h => Network.unique (List.finRange n) _ _ _ _ _ _ (List.nodup_finRange _)
    List.mem_finRange G.nonneg h (resolvent G), fun h => h.symm ▸ resolvent G⟩

variable {G} {Q : Fin n → Fin n → ℝ}

theorem applyP_eq (h : Voltages.Resolvent (List.finRange m) G.src G.dst G.weight Q)
    (x : Vec n) : Voltages.applyP (List.finRange n) Q x = P G *ᵥ x := by
  rw [(resolvent_iff G Q).mp h]
  funext i
  exact total_finRange _

theorem current_eq (h : Voltages.Resolvent (List.finRange m) G.src G.dst G.weight Q)
    (U : CutCertificate.Cut (Fin n) ℝ) :
    Voltages.current (List.finRange n) G.src G.dst G.weight Q U = current G U.side.toFinset := by
  rw [Voltages.current, applyP_eq h, UniformCut.RAM.indicator_eq]
  rfl

/-- The variational gap used by the cut proof is the hypothesis of
`fast_outflow` in the graph library. -/
theorem gap_iff (h : Voltages.Resolvent (List.finRange m) G.src G.dst G.weight Q) :
    Slow.Gap (List.finRange n) (Voltages.applyP (List.finRange n) Q) ↔ Fast G := by
  simp only [Slow.Gap, Fast, total_finRange, applyP_eq h]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  change dotProduct x x ≤ 4 * dotProduct x (x - P G *ᵥ x) ↔ _
  rw [dotProduct_sub]
  constructor <;> intro hgap <;> linarith

end Electrical
end
end GraphAlgorithms

namespace UniformCut.Valid
open GraphAlgorithms GraphAlgorithms.Electrical CutCertificate
open MatrixAlgorithms (Vec)
noncomputable section

variable {n m : ℕ} {src dst : Fin m → Fin n} {ell : ℝ}
    {lam load : Vec m} {x : Walk (Fin n) (Fin m) ℝ}
    (v : Valid (List.finRange n) (List.finRange m) src dst ell lam load x)

/-- Use the rates from this particular walk, independently of its capacities. -/
def rateGraph : GraphAlgorithms.Graph n m := ⟨src, dst, x.w, fun e => (v.ratePos e).le⟩

/-- For a valid walk, each prescribed load is attained by an actual cut.
The maximizing cut may differ from edge to edge. -/
theorem load_formula (e : Fin m) :
    IsGreatest (Set.range (fun S : Finset (Fin n) => |current v.rateGraph S e| / x.c e))
      (load e) := by
  have kernel : x.P = P v.rateGraph := (resolvent_iff v.rateGraph _).mp v.equation
  have variation : x.tv e = tv (P v.rateGraph (src e)) (P v.rateGraph (dst e)) := by
    have h := v.variation e
    rw [total_finRange] at h
    simp only [mag_eq_abs, kernel, abs_sub_comm (P v.rateGraph (dst e) _)] at h
    unfold tv
    linarith
  have eq : load e = v.rateGraph.weight e / x.c e *
      tv (P v.rateGraph (v.rateGraph.src e)) (P v.rateGraph (v.rateGraph.dst e)) := by
    change load e = x.w e / x.c e * tv (P v.rateGraph (src e)) (P v.rateGraph (dst e))
    rw [← variation, div_mul_eq_mul_div, eq_div_iff (v.capPos e).ne', mul_comm, v.loads]
  rw [eq]
  exact GraphAlgorithms.Electrical.load_formula v.rateGraph e _ (v.capPos e)

end
end UniformCut.Valid

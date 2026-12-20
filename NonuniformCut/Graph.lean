import NonuniformCut.Gap
import RealRAM.FrontierEnergy
import RealRAM.Sparse

/-! Evaluate either the capacity or the demand of a cut on an edge list.
Each edge contributes in its stored orientation, so there is no factor of two. -/
noncomputable section
namespace SC
open Finset Matrix RealRAM

variable {n m k : ℕ} (G : Graph n m)

/-- Interpret the endpoints and weights as sparse matrix entries. -/
def graphWeights : Fin n → Fin n → ℝ := (COO.mk G.src G.dst G.weight).matrix

theorem graphWeights_nonneg (i j : Fin n) : 0 ≤ graphWeights G i j := by
  simp only [graphWeights, COO.matrix, Matrix.of_apply]
  exact sum_nonneg fun e _ => ite_nonneg (G.nonneg e) le_rfl

/-- Parallel entries add, including for nonsymmetric distance functions. -/
theorem cost_graphWeights (d : Fin n → Fin n → ℝ) :
    cost (graphWeights G) d = ∑ e, G.weight e * d (G.src e) (G.dst e) := by
  let A := COO.mk G.src G.dst G.weight
  change (∑ i, (A.matrix *ᵥ d i) i) = _
  simp_rw [COO.mul_apply]
  rw [sum_comm]
  simp [A]

theorem graph_cut_cost (S : Finset (Fin n)) :
    cost (graphWeights G) (cut S) = Cut.capacity G S := by
  simp [cost_graphWeights, cut, Cut.capacity, mul_ite]

/-- Uniform exact-real RAM cost for the cut objective, with input given by
the edge list and the membership vector. No dense matrix is allocated. -/
theorem graph_cut_work : Cslib.GenericRAM.Algebraic.RealComputableInO
    (fun a : Cut.Instance => cost (graphWeights a.graph) (cut a.side)) (· + 1) Cut.Instance.m := by
  simp_rw [graph_cut_cost]
  exact MatrixAlgorithms.Cut.capacity_work

/-- A stored membership vector suffices to evaluate one cut weight in one pass. -/
theorem graph_cut_spec {s : Memory} {a out : BankId} {S : Finset (Fin n)}
    (hg : G.Stored s) (hw : 0 ≠ out) (ha : a ≠ out) (hx : Holds a (Cut.indicator S) s) :
    Hoare (Graph.quadratic a out) (· = s)
      (fun t => ScalarFrame out s t ∧ t.scalar out 0 = cost (graphWeights G) (cut S))
      (3 + (3 + m * 25)) := by
  rw [graph_cut_cost, ← Cut.energy_eq_capacity]
  exact Graph.quadratic_spec hg hw ha hx

/-- Two graphs can have different edge lists. One positive non-loop demand
edge suffices for the nonuniform gap theorem. -/
theorem graph_integrality_gap (C : Graph n m) (D : Graph n k)
    (hD : ∃ e, D.src e ≠ D.dst e ∧ 0 < D.weight e) :
    ∃ S : Finset (Fin n), 0 < Cut.capacity D S ∧
      (∀ T, 0 < Cut.capacity D T →
        Cut.capacity C S / Cut.capacity D S ≤ Cut.capacity C T / Cut.capacity D T) ∧
      sdpValue (graphWeights C) (graphWeights D) ≤ Cut.capacity C S / Cut.capacity D S ∧
      Cut.capacity C S / Cut.capacity D S ≤
        loss (Fin n) * sdpValue (graphWeights C) (graphWeights D) := by
  obtain ⟨e, hne, hp⟩ := hD
  have pos : 0 < graphWeights D (D.src e) (D.dst e) := by
    simp only [graphWeights, COO.matrix, Matrix.of_apply]
    exact sum_pos' (fun i _ => ite_nonneg (D.nonneg i) le_rfl)
      ⟨e, mem_univ _, by simpa using hp⟩
  simpa only [graph_cut_cost, loss_formula] using
    integrality_gap _ _ (graphWeights_nonneg C) (graphWeights_nonneg D)
      ⟨D.src e, D.dst e, hne, pos⟩

end SC

import NonuniformCut.Gap
import GraphAlgorithms.Energy
import MatrixAlgorithms.Sparse

/-! Evaluate either the capacity or the demand of a cut on an edge list.
Each edge contributes in its stored orientation, so there is no factor of two. -/
noncomputable section
namespace SC
open Finset Matrix GraphAlgorithms MatrixAlgorithms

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

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic in
/-- On a supplied membership vector, even for empty or full sides, write the
cost to the caller's output address. Other cells may hold arbitrary live data. -/
theorem graph_cut_spec (S : Finset (Fin n)) {w out : ℕ} {s : Scan.D}
    (wide : 6 ≤ w) (fit : InputFits w (EnergyInput.mk n m G (Cut.indicator S)).cells)
    (stored : OutputsSlice s.mem 0 (EnergyInput.mk n m G (Cut.indicator S)).cells)
    (ptr : s.regs 11 = .inl out) (room : out < 2^w) :
    ∃ t, ExecWithin w energyAt s t (17*m + 13) ∧ RAMLib.Frame (M := real) Set.univ {out} s t ∧
      t.mem out = .inr (cost (graphWeights G) (cut S)) ∧ t.regs 11 = .inl out := by
  rw [graph_cut_cost, ← Cut.energy_eq_capacity]
  exact energyAt_spec ⟨n, m, G, Cut.indicator S⟩ wide fit stored ptr room

/-- Uniform exact-real RAM cost for the cut objective, with input given by
the edge list and the membership vector. No dense matrix is allocated. -/
theorem graph_cut_work : Cslib.GenericRAM.Algebraic.RealComputableInO
    (fun a : Cut.Instance => cost (graphWeights a.graph) (cut a.side)) (· + 1) Cut.Instance.m := by
  simp_rw [graph_cut_cost]
  exact GraphAlgorithms.Cut.capacity_work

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

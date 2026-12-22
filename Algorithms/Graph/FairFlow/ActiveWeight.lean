import Algorithms.Graph.FairFlow.IncidentColumn

/-! Compute the root weight on the surviving subregion in the original
regional order. Outside the subregion this scan records the incident
capacity to the survivors, which later stages can ignore. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Sequence RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Network V E} {n w a p r j out z : ℕ} {s : D} {e : V ≃ Fin n}
    {q : Buckets V (E ⊕ E)} {A W : Finset V} {P : V → V}

def remainingWeight (G : Network V E) (P : V → V) (W : Finset V) (v : V) :=
  if v ∈ W then G.rootWeight P W v else G.incident W v

omit [Fintype V] in
theorem row_remainingWeight (adj : G.Adjacency q) (v : V) :
    Boundary.rowCharge q G.neighbor G.capacityAt (restricted e P W) v =
      remainingWeight G P W v := by
  unfold remainingWeight
  split
  · exact row_weight adj (by assumption)
  next outside =>
    rw [← row_incident (e := e) adj v v W,Boundary.rowCharge,Boundary.rowCharge]
    congr 1
    apply List.map_congr_left
    intro i _
    by_cases hi : G.neighbor i ∈ W <;> simp [Boundary.crossing,restricted,outside,hi]

def activeWeight := scanLabels markActive emitWeights

theorem WeightInput.activeWeight (h : WeightInput G e q a p w s) (adj : G.Adjacency q)
    (sub : W ⊆ A) (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (off : s.regs 11 = .inr 0) (tmp : s.regs 18 = .inl (z+n))
    (base : s.regs 16 = .inl (r+n+n)) (cur : s.regs 14 = .inl j) (len : s.regs 2 = .inl A.card)
    (dest : s.regs 15 = .inl out) (sep : p+n ≤ r) (gap : r+n+n ≤ j)
    (lo : j+A.card ≤ z) (high : z+n ≤ out) (room : out+A.card < 2^w)
    (row : OutputsSlice s.mem r (Refinement.row e P))
    (src : OutputsSlice s.mem j (vertices e A)) (act : OutputsSlice s.mem z (flags A W)) :
    ∃ t, ExecWithin w Traversal.activeWeight s t (32*G.regionSize A+22) ∧
      Kernel.Outside s t out A.card ∧ OutputsSlice t.mem out
        (Traversal.column A (remainingWeight G P W)) := by
  have fill := markActive_spec zero one off h.ncell tmp sep (by omega : r+n ≤ j)
    lo (by omega : z+n < 2^w) row src act
  exact h.scanColumn adj sub fill (fun v _ => row_remainingWeight adj v)
    zero one base cur len dest sep gap (by omega) room src

end GraphAlgorithms.Congestion.Network.Traversal

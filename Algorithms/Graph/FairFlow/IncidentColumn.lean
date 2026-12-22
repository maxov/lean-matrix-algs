import Algorithms.Graph.FairFlow.TrimLabels
import Algorithms.Graph.Congestion.WeightColumn
import Algorithms.Graph.Congestion.Theory.TrimIncidence

/-! Reuse the weighted boundary scan with a two-part partition.
For every regional vertex this gives the incident capacity across
the boundary of the removed vertices, in stable regional order. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Sequence RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Network V E} {n w a p r j out z : ℕ} {s : D} {e : V ≃ Fin n}
    {q : Buckets V (E ⊕ E)} {A W : Finset V}

omit [Fintype V] in
theorem row_incident (adj : G.Adjacency q) (u v : V) (R : Finset V) :
    Boundary.rowCharge q G.neighbor G.capacityAt (restricted e (fun _ => u) R) v =
      G.incident R v := by
  rw [incident,← adj.degree,Boundary.rowCharge]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases h : v ∈ R <;> by_cases hi : G.neighbor i ∈ R <;>
    simp [Boundary.crossing,restricted,label_eq,h,hi]

theorem WeightInput.scanColumn {P : V → V} {R : Finset V} {f : V → ℝ} {write : Block} {k : ℕ}
    (h : WeightInput G e q a p w s) (adj : G.Adjacency q) (sub : R ⊆ A)
    (fill : Fills e P A R p j r w s write (A.card*11+k))
    (value : ∀ v ∈ A, Boundary.rowCharge q G.neighbor G.capacityAt (restricted e P R) v = f v)
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (base : s.regs 16 = .inl (r+n+n)) (cur : s.regs 14 = .inl j) (len : s.regs 2 = .inl A.card)
    (dest : s.regs 15 = .inl out) (sep : p+n ≤ r) (gap : r+n+n ≤ j)
    (high : j+A.card ≤ out) (room : out+A.card < 2^w) (src : OutputsSlice s.mem j (vertices e A)) :
    ∃ t, ExecWithin w (scanLabels write emitWeights) s t (32*G.regionSize A+(17+k)) ∧
      Kernel.Outside s t out A.card ∧ OutputsSlice t.mem out (Traversal.column A f) := by
  obtain ⟨t,go,fr,v,values,_,_,keep⟩ := h.scan (body := emitWeights) (count := A.card)
    (cost := G.regionSize A*13+5) zero one base cur len sep gap (by omega) src sub
    fill (by omega : j+A.card ≤ out) (fun t => OutputsSlice t.mem out (Traversal.column A f))
    (by
      intro u below ptr count copy data
      rw [column_eq]
      exact emitCharges_spec adj value below ptr count
        (copy.trans dest) (by omega) (by omega) room data) (by decide)
  have := G.induced_size A
  exact ⟨t,go.mono (by omega),fr,Algebraic.Record.keepSlice values (fun i lo _ => keep i lo)⟩

def incidentColumn := scanLabels markRemoved emitWeights

theorem WeightInput.incidentColumn (h : WeightInput G e q a p w s) (adj : G.Adjacency q)
    (pos : 0 < n) (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (off : s.regs 11 = .inr 0) (tmp : s.regs 18 = .inl (z+n))
    (base : s.regs 16 = .inl (r+n+n)) (cur : s.regs 14 = .inl j) (len : s.regs 2 = .inl A.card)
    (dest : s.regs 15 = .inl out) (sep : p+n ≤ r) (gap : r+n+n ≤ j)
    (lo : j+A.card ≤ z) (high : z+n ≤ out) (room : out+A.card < 2^w)
    (src : OutputsSlice s.mem j (vertices e A)) (act : OutputsSlice s.mem z (flags A W)) :
    ∃ t, ExecWithin w Traversal.incidentColumn s t (32*G.regionSize A+21) ∧
      Kernel.Outside s t out A.card ∧ OutputsSlice t.mem out (Traversal.column A (G.incident (A \ W))) := by
  have fill := markRemoved_spec (r := r) pos zero one off h.ncell tmp (by omega : p+n ≤ j)
    lo (by omega : z+n < 2^w) src act
  exact h.scanColumn adj sdiff_subset fill (fun v _ => row_incident adj _ v _)
    zero one base cur len dest sep gap (by omega) room src

end GraphAlgorithms.Congestion.Network.Traversal

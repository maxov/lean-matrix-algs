import Algorithms.Graph.Congestion.WithLabels
import Algorithms.Matrix.Indexed.ChargeRows

/-! Materialize the per-vertex weights for subsequent game scans.
Only the requested output column changes in memory. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Sequence RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Network V E} {n w a p r j out : ℕ} {s : D} {e : V ≃ Fin n}
    {q : Buckets V (E ⊕ E)} {P : V → V} {A : Finset V}

def charges (G : Network V E) (P : V → V) (A : Finset V) : Cells :=
  (vertexOrder A).map fun v => .inr (G.rootWeight P A v)

theorem charges_length (G : Network V E) (P : V → V) (A : Finset V) :
    (charges G P A).length = A.card := by
  rw [charges,List.length_map,(vertexOrder_perm A).length_eq,length_toList]

def emitWeights : Block :=
  .seq (.op (.copy 3 14)) <| .seq (.op (.alu .wordAdd 7 ![14,2])) <|
    .seq (.op (.copy 6 15)) Boundary.chargeRows

theorem emitCharges_spec {R : Finset V} {f : V → ℝ} (adj : G.Adjacency q)
    (value : ∀ v ∈ A, Boundary.rowCharge q G.neighbor G.capacityAt (restricted e P R) v = f v)
    (below : ReadsBelow e P a p q G R w s)
    (ptr : s.regs 14 = .inl j) (len : s.regs 2 = .inl A.card) (dest : s.regs 15 = .inl out)
    (low : p+n ≤ j) (high : j+A.card ≤ out) (room : out+A.card < 2^w)
    (data : OutputsSlice s.mem j (vertices e A)) :
    ∃ t, ExecWithin w emitWeights s t (G.regionSize A*13+5) ∧ t.regs 7 = .inl (j+A.card) ∧
      Kernel.Outside s t out A.card ∧ OutputsSlice t.mem out ((vertexOrder A).map (fun v => .inr (f v))) := by
  have init := exec_copy (dst := 3) ptr (by omega : j < 2^w)
  have stop := exec_wordAdd (x := s.set 3 (.inl j)) (dst := 7) (a := 14) (b := 2)
    (u := j) (v := A.card) ptr len (by omega : j+A.card < 2^w)
  let d := (s.set 3 (.inl j)).set 7 (.inl (j+A.card))
  have write := exec_copy (s := d) (dst := 6) (a := 15) (n := out) dest (by omega : out < 2^w)
  let u := d.set 6 (.inl out)
  have length := (vertexOrder_perm A).length_eq.trans (length_toList _)
  obtain ⟨t,go,result,rest⟩ := Boundary.chargeRows_spec (s := u) (r := out) (j := j)
    (e := e) (q := q) (p := p) (a := a) (other := G.neighbor) (wt := G.capacityAt)
    (owner := restricted e P R) (by omega : p+n ≤ 2^w) (by omega) (vertexOrder A)
    data rfl (by rw [length]; rfl) rfl (by omega) (by omega) (by
      intro v regs mem
      apply below v _ (fun i hi => mem i (by omega))
      intro i hi
      apply (regs i hi).trans
      simp at hi
      rcases hi with rfl|rfl|rfl|rfl <;> rfl)
  have cost := rows_cost_le adj A (le_refl 13)
  rw [length] at rest
  refine ⟨t,(init.within.seq (stop.within.seq (write.within.seq go))).mono (by omega),
    (Frame.saved go 7 (by decide)).trans rfl,rest,?_⟩
  have eq := List.map_congr_left (l := vertexOrder A) (f := fun v => Sum.inr (α := ℕ)
    (Boundary.rowCharge q G.neighbor G.capacityAt (restricted e P R) v))
    (g := fun v => .inr (f v)) (fun v hv =>
      congrArg Sum.inr (value v (mem_toList.mp ((vertexOrder_perm A).mem_iff.mp hv))))
  rw [eq] at result
  exact result

theorem emitWeights_spec (adj : G.Adjacency q) (below : ReadsBelow e P a p q G A w s)
    (ptr : s.regs 14 = .inl j) (len : s.regs 2 = .inl A.card) (dest : s.regs 15 = .inl out)
    (low : p+n ≤ j) (high : j+A.card ≤ out) (room : out+A.card < 2^w)
    (data : OutputsSlice s.mem j (vertices e A)) :
    ∃ t, ExecWithin w emitWeights s t (G.regionSize A*13+5) ∧ t.regs 7 = .inl (j+A.card) ∧
      Kernel.Outside s t out A.card ∧ OutputsSlice t.mem out (charges G P A) :=
  emitCharges_spec (f := G.rootWeight P A) adj (fun _ hv => row_weight adj hv)
    below ptr len dest low high room data

def weightColumn : Block := withLabels emitWeights

theorem WeightInput.column (h : WeightInput G e q a p w s) (adj : G.Adjacency q)
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1) (base : s.regs 16 = .inl (r+n+n))
    (cur : s.regs 14 = .inl j) (len : s.regs 2 = .inl A.card) (dest : s.regs 15 = .inl out)
    (sep : p+n ≤ r) (gap : r+n+n ≤ j) (high : j+A.card ≤ out) (room : out+A.card < 2^w)
    (row : OutputsSlice s.mem r (Refinement.row e P)) (src : OutputsSlice s.mem j (vertices e A)) :
    ∃ t, ExecWithin w weightColumn s t (29*G.regionSize A+19) ∧
      Kernel.Outside s t out A.card ∧ OutputsSlice t.mem out (charges G P A) := by
  obtain ⟨t,go,fr,v,values,_,_,keep⟩ := h.visit (body := emitWeights) (count := A.card)
    (cost := G.regionSize A*13+5) zero one base cur len sep gap (by omega) row src high
    (fun v => OutputsSlice v.mem out (charges G P A)) (by
      intro u below ptr count copy data
      exact emitWeights_spec adj below ptr count (copy.trans dest) (by omega) high room data)
    (by decide)
  have := G.induced_size A
  exact ⟨t,go.mono (by omega),fr,Algebraic.Record.keepSlice values (fun i lo _ => keep i lo)⟩

end GraphAlgorithms.Congestion.Network.Traversal

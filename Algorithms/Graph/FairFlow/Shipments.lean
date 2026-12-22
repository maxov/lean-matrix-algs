import Algorithms.Graph.FairFlow.LayerWriter
import Algorithms.Matrix.Sparse.Diffusion.Write

/-! Number shipments in regional order. Scattering their amounts
into physical coordinates gives the outgoing and incoming totals. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms COO.Diffusion RAMLib Finset
variable {V : Type} [Fintype V] [DecidableEq V] {A : Finset V} {us : List (Shipment V)}
    {d : V → ℝ}

def shipmentsTable (A : Finset V) (us : List (Shipment V)) :=
  (COO.ofStream A A us).reindex (physical A) (physical A)

def localMass (A : Finset V) (d : V → ℝ) : Vec (Fintype.card ↥A) :=
  fun i => d (regionOrder A i)

theorem LocalTransfers.triples (h : LocalTransfers A us) :
    (shipmentsTable A us).triples = COO.numbered (localIndex A) (localIndex A) us :=
  COO.ofStream_numbered _ _ _ _ localIndex_eq localIndex_eq h

omit [Fintype V] in
theorem LocalTransfers.restrict (h : LocalTransfers A us) :
    COO.restrictStream A A us = us :=
  List.filter_eq_self.mpr (fun v hv => decide_eq_true (h v hv))

theorem LocalTransfers.endpoint (h : LocalTransfers A us) (j : Fin (Fintype.card ↥A)) :
    endpointSum (shipmentsTable A us) j =
      (outgoing us).1 (regionOrder A j) + (incoming us).1 (regionOrder A j) := by
  unfold outgoing incoming
  conv_rhs =>
    rw [← h.restrict,COO.scatter_spec,COO.scatter_spec]
    rw [← List.ofFn_get (COO.restrictStream A A us)]
    simp only [List.map_ofFn,List.sum_ofFn,Function.comp_def]
  simp only [endpointSum,Kernel.scattered,Pi.zero_apply,zero_add,shipmentsTable,COO.reindex,
    COO.ofStream,Function.comp_apply,Equiv.eq_symm_apply,physical,Equiv.trans_apply,
    EmbeddingLike.apply_eq_iff_eq,Subtype.ext_iff]

theorem LocalTransfers.remaining (h : LocalTransfers A us) (d : V → ℝ) :
    fieldCells (COO.Diffusion.residual (shipmentsTable A us) (localMass A (fun v => 2*d v))) =
    (vertexOrder A).map (fun v => Sum.inr (α := ℕ) (diagonalMass d us v / (2*d v))) := by
  rw [← column_eq]
  apply congrArg List.ofFn
  funext j
  simp only [COO.Diffusion.residual,localMass,h.endpoint,diagonalMass,sub_add_eq_sub_sub]

theorem local_keys (A : Finset V) :
    keyCells (n := Fintype.card ↥A) id =
      (vertexOrder A).map (fun v => Sum.inl (β := ℝ) (localIndex A v)) := by
  rw [vertexOrder,← Sequence.suborder_map (Fintype.equivFin V).symm A]
  apply congrArg List.ofFn
  funext j
  change Sum.inl (β := ℝ) j.val = Sum.inl (localIndex A (regionOrder A j))
  simp [localIndex]

theorem LocalTransfers.scaled (h : LocalTransfers A us) (d : V → ℝ) :
    let mat := shipmentsTable A us
    let a := localMass A (fun v => 2*d v)
    fieldCells (COO.Diffusion.normalized a mat.row mat.value) =
      us.map (fun x => Sum.inr (α := ℕ) (x.2.2 / (2*d x.1))) ∧
    fieldCells (COO.Diffusion.normalized a mat.col mat.value) =
      us.map (fun x => Sum.inr (α := ℕ) (x.2.2 / (2*d x.2.1))) := by
  dsimp only
  constructor <;> conv_rhs => rw [← h.restrict,← List.ofFn_get (COO.restrictStream A A us),List.map_ofFn]
  all_goals
    apply congrArg List.ofFn
    funext j
    simp [COO.Diffusion.normalized,localMass,shipmentsTable,physical,COO.reindex,COO.ofStream]

theorem LocalTransfers.keys (h : LocalTransfers A us) :
    keyCells (shipmentsTable A us).row =
      us.map (fun x => Sum.inl (β := ℝ) (localIndex A x.1)) ∧
    keyCells (shipmentsTable A us).col =
      us.map (fun x => Sum.inl (β := ℝ) (localIndex A x.2.1)) := by
  have eq := h.triples
  simp only [COO.triples,COO.numbered,Prod.mk.injEq] at eq
  have lift {m n : ℕ} (f : Fin m → Fin n) :
      keyCells f = (indices f).map (Sum.inl (β := ℝ)) := by
    simp [keyCells,indices,Function.comp_def]
  rw [lift,lift,eq.1,eq.2.1]
  simp [Function.comp_def]

theorem LocalTransfers.cells (h : LocalTransfers A us) (d : V → ℝ) :
    COO.Diffusion.cells (shipmentsTable A us) (localMass A (fun v => 2*d v)) =
      layerCells A d us := by
  have count := congrArg List.length h.restrict
  have sz := (vertexOrder_perm A).length_eq.trans (length_toList A)
  rw [COO.Diffusion.cells,indexRow,indexRow,valueRow,h.keys.1,h.keys.2,
    local_keys,h.remaining,h.scaled d |>.1,h.scaled d |>.2,layerCells,localCells,COO.numbered_cells]
  simp only [count,Fintype.card_coe,projectionRecords,List.length_map,List.length_append,sz,
    List.map_map,List.map_append,Function.comp_def,weightedEntry,transposeEntry,
    List.append_assoc,List.nil_append,Nat.add_assoc,List.cons_append]

end GraphAlgorithms.Congestion.Network.Traversal

import Algorithms.Foundations.Sequence.Suborder
import Algorithms.Graph.FairFlow.Units
import Algorithms.Graph.Incidence.Compress

/-! Match the RAM's stable order with an explicit numbering of the
normalized network. Each retained edge has a unique original slot. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms MatrixAlgorithms.Indexed.Select RAMLib.Sequence
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

def liveOrder := suborder (Fintype.equivFin E).symm (live G.cap)

def liveIndex (i : Fin (Fintype.card ↥(live G.cap))) : Fin (Fintype.card E) :=
  Fintype.equivFin E (G.liveOrder i).val

theorem live_selection : Selection G.indexed.inUnits.weight G.liveIndex := by
  unfold Selection liveIndex liveOrder
  rw [suborder_scan (Fintype.equivFin E).symm (live G.cap) (Fintype.equivFin E)]
  have test (i : Fin (Fintype.card E)) :
      decide ((Fintype.equivFin E).symm i ∈ live G.cap) = keep G.indexed.inUnits.weight i := by
    simp [keep,Graph.inUnits,div_eq_zero_iff,G.indexed.unitWeight_pos.ne']
    rfl
  simp only [test,Equiv.apply_symm_apply]
  exact List.map_id _

theorem retained_coords :
    G.indexed.inUnits.coords.retain G.liveIndex = (G.normalized.indexedBy G.liveOrder).coords := by
  have eq (i) : (Fintype.equivFin E).symm (G.liveIndex i) = (G.liveOrder i).val :=
    (Fintype.equivFin E).symm_apply_apply _
  simp [COO.retain,Graph.coords,Graph.inUnits,indexed_unit,Function.comp_def]
  simp [indexed,indexedBy,normalized,eq]

theorem live_reduced :
    Edges.reduceInput ⟨_,_,G.indexed⟩ =
      (Fintype.card V,G.unitCap,indices G.liveIndex,
        (G.normalized.indexedBy G.liveOrder).coords.triples) := by
  rw [Edges.reduceInput_eq G.live_selection,Edges.reduced,G.indexed_unit,G.retained_coords]

def CompactRun (G : Network V E) :=
  let w := Cslib.WordRAM.logWidth 8 (Fintype.card V+Fintype.card E)
  let xs := Edges.graphEnc.encode ⟨_,_,G.indexed⟩
  let ys := Edges.reducedEnc.encode (Fintype.card V,G.unitCap,indices G.liveIndex,
    (G.normalized.indexedBy G.liveOrder).coords.triples)
  InputFits w xs ∧ Selection G.indexed.inUnits.weight G.liveIndex ∧
    ∃ j, ExecutesSlice w (Edges.reduceGraph.program 14) (.initList (.inl 0) xs) ys j ∧
      j ≤ 65*Fintype.card E+75

theorem compact_run : G.CompactRun := by
  let w := Cslib.WordRAM.logWidth 8 (Fintype.card V+Fintype.card E)
  obtain ⟨wide,room⟩ := space_of_width (le_refl w)
  have fit : COO.width (Fintype.card E)+1+4*(Fintype.card E+1)+Fintype.card V < 2^w := by
    unfold COO.width COO.height COO.weights COO.columns; omega
  have input := G.unit_run.1
  refine ⟨input,G.live_selection,?_⟩
  rw [← G.live_reduced]
  exact Edges.reduceGraph_time.executesSlice (a := ⟨_,_,G.indexed⟩) ⟨⟨wide,input,rfl⟩,fit⟩
    ((by decide : Edges.reduceGraph.size < 2^8).trans_le (Nat.pow_le_pow_right (by decide) wide))

end GraphAlgorithms.Congestion.Network

import Algorithms.Graph.FairFlow.Theory.LocalIndex

/-! Split a solver vector into the selected vertices and the hub
suffix. This applies to input owner labels and output cut masks. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Traversal RAMLib.Sequence
variable {V α : Type} [Fintype V] [DecidableEq V] {U : Finset V}

theorem read_nodes (f : ↥(retained U) → α) :
    List.ofFn (fun j => f ((vertices U).symm ((Fintype.equivFin _).symm j))) =
      List.ofFn (fun i => f (leaf (regionOrder U i))) ++ hubs.map (fun i => f (hub U i)) := by
  let g (x : V ⊕ Option Bool) := if h : x ∈ retained U then f ⟨x,h⟩ else f (hub U none)
  have eq (v : ↥(retained U)) : g v.val = f v := by simp [g,v.property]
  simp only [vertices,orderPerm,Equiv.symm_symm,Equiv.trans_apply,Equiv.apply_symm_apply]
  have read := (nodes_spec (regionOrder U)).read g
  simp only [eq] at read
  rw [nodeOrder,read]
  simp only [nodes,List.map_append,List.map_map,leafList,List.map_ofFn,Function.comp_def]
  congr 1
  · apply congrArg List.ofFn
    funext i
    exact eq (leaf _)
  apply List.map_congr_left
  exact fun i _ => eq (hub U i)

theorem label_index (P : V → V) (i : Fin (Fintype.card ↥U)) :
    address U (label (regionOrder U) P (leaf (regionOrder U i))).val =
      (lastMatch (labels (Fintype.equivFin V) P ∘ selection U) i).val := by
  have eq : localName (regionOrder U) P = lastMatch (labels (Fintype.equivFin V) P ∘ selection U) := by
    apply lastMatch_congr
    intro j k
    simp [labels,selection]
  simp only [label,leaf,Subtype.coe_eta,Equiv.symm_apply_apply,address,Sum.elim_inl,localIndex_at,eq]

end GraphAlgorithms.Congestion.Network.Regional

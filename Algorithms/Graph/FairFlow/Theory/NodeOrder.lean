import Algorithms.Graph.FairFlow.Theory.LocalFamilies
import Algorithms.Foundations.Sequence.ScanOrder

/-! The local solver uses the selected leaf order followed by the root,
source and sink. The same three ordinals index the matching spokes. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Finset RAMLib.Sequence
variable {V : Type} {U : Finset V} {k : ℕ} (o : Fin k ≃ ↥U)

def hubs : List (Option Bool) := [none,source,sink]

def hubIndex : Option Bool → Fin 3
  | none => 0
  | some true => 1
  | some false => 2

def leafList := List.ofFn fun i => (o i).val

theorem leafList_spec : Enumerates U (leafList o) := by
  constructor
  · rw [leafList,List.nodup_ofFn]
    exact Subtype.val_injective.comp o.injective
  intro v
  rw [leafList,List.mem_ofFn]
  constructor
  · rintro ⟨j,rfl⟩
    exact (o j).property
  exact fun h => ⟨o.symm ⟨v,h⟩,congrArg Subtype.val (o.apply_symm_apply _)⟩

def nodes := (leafList o).map Sum.inl ++ hubs.map (Sum.inr (α := V))

theorem nodes_spec : Enumerates (retained U) (nodes o) := by
  constructor
  · exact nodup_sum (leafList_spec o).nodup (by decide : hubs.Nodup)
  rintro (v|(_|(_|_))) <;> simp [nodes,retained,hubs,source,sink,(leafList_spec o).mem]

variable [DecidableEq V]

def nodeOrder := (nodes_spec o).order

theorem leaf_address (i : Fin k) :
    ((nodeOrder o).symm (leaf (o i))).val = i.val := by
  apply (nodes_spec o).address
  rw [nodes,List.getElem?_append_left (by simp [leafList])]
  simp [leafList,leaf]

theorem hub_address (i : Option Bool) :
    ((nodeOrder o).symm (hub U i)).val = k+(hubIndex i).val := by
  apply (nodes_spec o).address
  rw [nodes,List.getElem?_append_right (by simp [leafList])]
  simp only [List.length_map,leafList,List.length_ofFn,Nat.add_sub_cancel_left]
  rcases i with _|(_|_) <;> rfl

end GraphAlgorithms.Congestion.Network.Regional
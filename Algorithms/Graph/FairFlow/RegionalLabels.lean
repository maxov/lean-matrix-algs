import Algorithms.Graph.FairFlow.Theory.ReadNodes
import Algorithms.Graph.FairFlow.LevelOrder

/-! The terminal pair and a complete row of solver labels. The
ordinary labels come from grouping the selected global labels. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Finset Traversal RAMLib.Sequence MatrixAlgorithms MatrixAlgorithms.Indexed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V : Type} [DecidableEq V] [Fintype V] (U : Finset V)

theorem terminals :
    Workspace.keys (Balance.terminals (vertices U (hub U source)) (vertices U (hub U sink))) =
      [.inl (U.card+1),.inl (U.card+2)] := by
  simp only [Workspace.keys,List.ofFn_succ,List.ofFn_zero]
  change ([.inl (Fintype.equivFin _ (vertices U (hub U source))).val,
    .inl (Fintype.equivFin _ (vertices U (hub U sink))).val] : Cells) = _
  rw [key,key]
  rfl

def labelsRow (P : V → V) :=
  labels (Fintype.equivFin _) (vertices U ∘ label (regionOrder U) P ∘ (vertices U).symm)

theorem row_words (P : V → V) :
    Levels.words (labelsRow U P) =
      Levels.words (lastMatch (labels (Fintype.equivFin V) P ∘ selection U)) ++
        [.inl U.card,.inl (U.card+1),.inl (U.card+2)] := by
  let f (v : ↥(retained U)) : ℕ ⊕ ℝ :=
    .inl (address U (label (regionOrder U) P v).val)
  simp only [Levels.words,labelsRow,labels,Function.comp_apply,key]
  rw [read_nodes f]
  simp only [f,label_index]
  rfl

def regionalRows (U : Finset V) (ps : List (V → V)) :=
  (concreteLevels (Fintype.equivFin V) id ps).map (labelsRow U)

theorem rowCount {U : Finset V} {ps : List (V → V)} : (regionalRows U ps).length = ps.length+1 := by
  rw [regionalRows,List.length_map,← (concreteLevels_same (Fintype.equivFin V) id ps).length_eq,levels_length]

theorem arrays (ps : List (V → V)) :
    LevelOrder.arrays (numberLevels (vertices U) (parts (regionOrder U) ps)) =
      (concreteLevels (Fintype.equivFin V) id ps).map (labelsRow U) := by
  rw [LevelOrder.arrays,numberLevels,parts,List.map_map,List.map_map]
  rfl

end GraphAlgorithms.Congestion.Network.Regional

import Algorithms.Graph.FairFlow.PruneTests
import Algorithms.Graph.Congestion.WeightColumn
import Algorithms.Matrix.Indexed.GroupSum

/-! Boundary charges on the whole vertex list are boundary degrees.
Their group sums give the global cut capacities used by every region. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (P : V → V)
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

theorem root_full : G.rootWeight P univ = G.degree P := by
  apply SamePartition.degree
  intro x y
  simp [refine_eq,label_eq]

def degrees := G.degree P ∘ (enumV).symm

theorem charges_full : charges G P univ = Mark.fields (degrees G P) := by
  simp [charges,root_full,vertexOrder,List.map_ofFn,Mark.fields,degrees,Function.comp_def]

theorem block_totals :
    Kernel.scattered (labels enumV P) (degrees G P) 0 ∘ labels enumV P =
      (pruneBatch G P).values := by
  funext i
  rw [Function.comp_apply,Kernel.scattered,Pi.zero_apply,zero_add]
  change _ = G.cut (block P (P ((enumV).symm i)))
  rw [← G.block_degree,block,sum_filter]
  apply Fintype.sum_equiv (enumV).symm
  intro j
  simp [labels,degrees,eq_comm]

end GraphAlgorithms.Congestion.Network.Traversal

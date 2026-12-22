import Algorithms.Foundations.Sequence.Suborder

/-! Each recursive region inherits the vertex order of the original
graph. Filtering a parent region again gives the child's own indices. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset RAMLib.Sequence
variable {V : Type} [DecidableEq V] [Fintype V]

/-- The order inherited by a recursive region from the input vertex array. -/
def vertexOrder (A : Finset V) : List V :=
  (List.ofFn (Fintype.equivFin V).symm).filter (· ∈ A)

theorem vertexOrder_perm (A : Finset V) : (vertexOrder A).Perm A.toList := by
  have h := Suborder.enumerates (Fintype.equivFin V).symm A
  exact (List.perm_ext_iff_of_nodup h.nodup (nodup_toList _)).mpr
    fun v => (h.mem v).trans mem_toList.symm

theorem vertexOrder_filter {A B : Finset V} (sub : B ⊆ A) :
    (vertexOrder A).filter (· ∈ B) = vertexOrder B := by
  rw [vertexOrder,vertexOrder,List.filter_filter]
  congr 1
  funext x
  by_cases h : x ∈ B
  · simp [h,sub h]
  simp [h]

namespace Traversal

def regionOrder (A : Finset V) := suborder (Fintype.equivFin V).symm A

theorem regionOrder_map {α : Type} (A : Finset V) (f : V → α) :
    List.ofFn (fun i => f (regionOrder A i)) = (vertexOrder A).map f :=
  suborder_map (Fintype.equivFin V).symm A f

end Traversal
end GraphAlgorithms.Congestion.Network

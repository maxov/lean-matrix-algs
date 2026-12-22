import Algorithms.Graph.FairFlow.ForestOrder
import Algorithms.Foundations.Sequence.SelectedIndices

/-! Scan each regional column in physical order. A retained edge uses
its original slot even if earlier flow entries were zero. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Traversal Extractor Finset RAMLib.Sequence
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E) (A : Finset V)
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "ord" => Equiv.symm (Fintype.equivFin E)
open MatrixAlgorithms RAMLib.Algebraic
def leafRecord (base i : ℕ) (d : ℝ) : Cells :=
  [.inl (base+2*i),.inr d]

def edgeRecordAt (base nodes i x y : ℕ) (d : ℝ) : Cells :=
  [.inl (nodes+3*i),.inl (base+2*x),.inl (base+2*y),.inr d]

local notation "base" => leafBase N (pathWidth V)
local notation "nodes" => nodeBase N (pathWidth V)

theorem balance_records (d : V → ℝ) (sub : live d ⊆ A) :
    balanceData (forestLayout G A) d =
      (selectedIndices (vertexOrder A) (fun v => decide (d v ≠ 0))).flatMap
        (fun i => leafRecord base i.val (d ((vertexOrder A).get i))) := by
  rw [balanceData,balanceStack_local _ sub]
  apply selected_records
  intro i _
  let v := (vertexOrder A).get i
  have hv : v ∈ A := mem_toList.mp ((vertexOrder_perm A).mem_iff.mp (List.get_mem _ _))
  have atIndex : (vertexOrder A)[i.val]? = some v := List.getElem?_eq_getElem i.isLt
  have addr : localIndex A v = i.val := by
    rw [localIndex,dite_eq_left hv]
    exact (Suborder.enumerates (Fintype.equivFin V).symm A).address atIndex
  unfold Column.pair
  rw [forest_id G A v hv,addr]
  rfl

omit [DecidableEq E] in
theorem flow_keys (f : E → ℝ) (sub : live f ⊆ live (G.induced A).cap) :
    ((G.induced A).flowStack f).reverse = (ordinaryKeys G A).filter (fun i => decide (f i ≠ 0)) := by
  have ends (i : E) (nz : f i ≠ 0) : G.src i ∈ A ∧ G.dst i ∈ A ∧ G.cap i ≠ 0 := by
    have h := (mem_live _ i).mp (sub ((mem_live f i).mpr nz))
    by_cases a : G.src i ∈ A <;> by_cases b : G.dst i ∈ A <;>
      simp_all [induced]
  change (G.flowStack f).reverse = _
  rw [flowStack_local G f (A := A) (fun e h => (ends e h).1),ordinaryKeys,outgoing,
    region_list,List.filter_filter]
  apply List.filter_congr
  intro e _
  by_cases ne : f e ≠ 0
  · simp [ne,(ends e ne).2]
  simp [ne]

theorem edge_records (f : E → ℝ) (sub : live f ⊆ live (G.induced A).cap) :
    edgeData (G.induced A) (forestLayout G A) f =
      (selectedIndices (ordinaryKeys G A) (fun i => decide (f i ≠ 0))).flatMap
        (fun i => let e := (ordinaryKeys G A).get i
                  edgeRecordAt base nodes i.val (localIndex A (G.src e)) (localIndex A (G.dst e)) (f e)) := by
  rw [edgeData,flow_keys G A f sub]
  apply selected_records
  intro i _
  let e := (ordinaryKeys G A).get i
  have he : e ∈ ordinaryKeys G A := List.get_mem ..
  obtain ⟨src,dst⟩ := List.mem_filter.mp he
  have pos : (ordinaryKeys G A)[i.val]? = some e := List.getElem?_eq_getElem i.isLt
  change rawEdge G (forestLayout G A) f e = _
  unfold rawEdge
  rw [forest_slot G A pos,forest_id G A _ ((mem_outgoing ..).mp src),
    forest_id G A _ (of_decide_eq_true dst).1]
  rfl

end GraphAlgorithms.Congestion.Network.Regional

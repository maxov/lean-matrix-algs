import Algorithms.Graph.Congestion.CoreStream
import Algorithms.Matrix.Sparse.RecordColumn
import Algorithms.Graph.FairFlow.Theory.LocalIndex

/-! Read ordinary arcs from the incidence buckets, followed by the
three spoke columns. All tests use just one endpoint or one weight. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Finset Traversal MatrixAlgorithms
variable {V E : Type} [DecidableEq V] [Fintype V] (G : Network V E)
    (U : Finset V) (c : Option Bool → V → ℝ) (nn : ∀ i v, v ∈ U → 0 ≤ c i v)

abbrev Record (V : Type) := (V ⊕ Option Bool) × (V ⊕ Option Bool) × ℝ

def internal (e : E) : Record V := (.inl (G.src e),.inl (G.dst e),G.cap e)

def spoke (x : Option Bool × V) : Record V := (.inr x.1,.inl x.2,c x.1 x.2)

theorem region_list : leafList (regionOrder U) = vertexOrder U := by
  simpa only [List.map_id_fun,id_eq,leafList] using regionOrder_map U (@id V)

variable [Fintype E]
local notation "ord" => Equiv.symm (Fintype.equivFin E)

def ordinaryKeys :=
  (outgoing G ord (regionOrder U)).filter (fun e => decide (G.dst e ∈ U ∧ G.cap e ≠ 0))

theorem ordinaryKeys_spec :
    RAMLib.Sequence.Enumerates (live (G.induced U).cap) (ordinaryKeys G U) := by
  refine ⟨List.Nodup.filter _ (outgoing_unique ..),?_⟩
  intro i
  by_cases hx : G.src i ∈ U <;> by_cases hy : G.dst i ∈ U <;>
    simp [ordinaryKeys,mem_outgoing,induced,hx,hy]

def spokeKeys :=
  (hubs ×ˢ vertexOrder U).filter (fun x => decide (c x.1 x.2 ≠ 0))

theorem edge_keys : edges G ord (regionOrder U) c nn =
    (ordinaryKeys G U).map Sum.inl ++ (spokeKeys U c).map Sum.inr := by
  simp only [edges,List.filter_append,List.filter_map,ordinaryKeys,spokeKeys,← region_list]
  congr 1 <;> apply congrArg (List.map _) <;> apply List.filter_congr
  · intro i hi
    have h := (mem_outgoing ..).mp hi
    simp [attach,induced,h]
  intro x hx
  have hv := ((leafList_spec _).mem _).mp (List.mem_product.mp hx).2
  simp [attach,hv]

def ordinary := (ordinaryKeys G U).map (internal G)

def stars := (spokeKeys U c).map (spoke c)

def recordCells (U : Finset V) := COO.Stream.entry (address U) (address U)

def arcRecords (G : Network V E) (U : Finset V) (c : Option Bool → V → ℝ) :=
  (ordinary G U ++ stars U c).flatMap (recordCells U)

theorem stream :
    (edges G ord (regionOrder U) c nn).map (G.attach U c nn).arc =
      ordinary G U ++ stars U c := by
  rw [edge_keys,List.map_append,List.map_map,List.map_map]
  refine congrArg₂ List.append (List.map_congr_left ?_) (List.map_congr_left ?_)
  · intro i hi
    obtain ⟨h,m⟩ := List.mem_filter.mp hi
    have hx := (mem_outgoing ..).mp h
    have hy := (of_decide_eq_true m).1
    simp [arc,attach,internal,induced,hx,hy]
  intro x hx
  have hv := (List.mem_product.mp (List.mem_filter.mp hx).1).2
  rw [(vertexOrder_perm _).mem_iff,mem_toList] at hv
  simp [arc,attach,spoke,hv]

theorem graph_cells [DecidableEq E] :
    (((G.compact U c nn).mapVertices (vertices U)).reindex (arcs G c nn)).indexed.cells =
      COO.triplesEnc.encode (COO.numbered (address U) (address U) (ordinary G U ++ stars U c)) := by
  rw [← stream G U c nn]
  exact core_cells (G.attach_supported U c nn) (edges_spec ..) (vertices U) (address U) key

end GraphAlgorithms.Congestion.Network.Regional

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

def stars :=
  ((hubs ×ˢ vertexOrder U).filter (fun x => decide (c x.1 x.2 ≠ 0))).map (spoke c)

theorem region_list : leafList (regionOrder U) = vertexOrder U := by
  simpa only [List.map_id_fun,id_eq,leafList] using regionOrder_map U (@id V)

variable [Fintype E]
local notation "ord" => Equiv.symm (Fintype.equivFin E)

def ordinary :=
  ((outgoing G ord (regionOrder U)).filter
    (fun e => decide (G.dst e ∈ U ∧ G.cap e ≠ 0))).map (internal G)

def recordCells (U : Finset V) := COO.Stream.entry (address U) (address U)

def arcRecords (G : Network V E) (U : Finset V) (c : Option Bool → V → ℝ) :=
  (ordinary G U ++ stars U c).flatMap (recordCells U)

theorem stream :
    (edges G ord (regionOrder U) c nn).map (G.attach U c nn).arc =
      ordinary G U ++ stars U c := by
  simp only [edges,List.filter_append,List.filter_map,List.map_append,List.map_map,
    ordinary,stars,← region_list]
  congr 1 <;> rw [← List.filterMap_eq_map,← List.filterMap_eq_map,
    List.filterMap_filter,List.filterMap_filter] <;> apply List.filterMap_congr rfl
  · intro i hi
    have h := (mem_outgoing ..).mp hi
    by_cases m : G.dst i ∈ U <;> simp [internal,arc,attach,induced,h,m]
  intro x hx
  have hv := ((leafList_spec _).mem _).mp (List.mem_product.mp hx).2
  simp [spoke,arc,attach,hv]

theorem graph_cells [DecidableEq E] :
    (((G.compact U c nn).mapVertices (vertices U)).reindex (arcs G c nn)).indexed.cells =
      COO.triplesEnc.encode (COO.numbered (address U) (address U) (ordinary G U ++ stars U c)) := by
  rw [← stream G U c nn]
  exact core_cells (G.attach_supported U c nn) (edges_spec ..) (vertices U) (address U) key

end GraphAlgorithms.Congestion.Network.Regional

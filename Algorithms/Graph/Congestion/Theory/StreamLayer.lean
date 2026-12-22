import Algorithms.Graph.Congestion.Theory.Implicit
import Algorithms.Matrix.Sparse.Theory.Stream
import Algorithms.Matrix.Sparse.Theory.Scatter

/-! Build a projection operator directly from sparse sends. Two
scatters give the total mass leaving and entering each vertex. Emit
one diagonal per local vertex and two entries per transfer. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms
variable {V : Type} [DecidableEq V]

def outgoing (xs : List (Shipment V)) :=
  COO.scatter xs Prod.fst (fun e => e.2.2)

def incoming (xs : List (Shipment V)) :=
  COO.scatter xs (fun e => e.2.1) (fun e => e.2.2)

def transposeEntry (x : Shipment V) : Shipment V := (x.2.1,x.1,x.2.2)

def weightedEntry (d : V → ℝ) (x : Shipment V) : Shipment V :=
  (x.1,x.2.1,x.2.2/(2*d x.1))

def projectionStream (A : Finset V) (d : V → ℝ) (xs : List (Shipment V)) :=
  let rows := (outgoing xs).1
  let cols := (incoming xs).1
  let diag := A.toList.map (fun u => (u,u,2*d u - rows u - cols u))
  (xs ++ xs.map transposeEntry ++ diag).map (weightedEntry d)

theorem shipment_total (xs : List (Shipment V)) (u v : V) :
    COO.total xs u v = shipments xs u v := by
  induction xs with
  | nil => simp [COO.total,shipments]
  | cons e xs ih =>
    simp only [COO.total,List.map_cons,List.sum_cons,shipments,List.foldr_cons,augment] at ih ⊢
    rw [ih]
    simp [eq_comm,add_comm]

theorem reverse_total (xs : List (Shipment V)) (u v : V) :
    COO.total (xs.map transposeEntry) u v = COO.total xs v u := by
  simp [COO.total,Function.comp_def,transposeEntry,and_comm]

theorem scale_total (xs : List (Shipment V)) (d : V → ℝ) (u v : V) :
    COO.total (xs.map (weightedEntry d)) u v = COO.total xs u v / (2*d u) := by
  induction xs with
  | nil => simp [COO.total]
  | cons e xs ih =>
    simp only [COO.total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,add_div]
    by_cases h : u = e.1 <;> simp [weightedEntry,h,ite_div]

theorem diag_total (A : Finset V) (d : V → ℝ) {u : V} (hu : u ∈ A) (v : V) :
    COO.total (A.toList.map (fun x => (x,x,d x))) u v = if u = v then d u else 0 := by
  rw [COO.total,List.map_map,← List.sum_toFinset _ A.nodup_toList,toList_toFinset]
  rw [sum_eq_single_of_mem u hu]
  · simp [eq_comm]
  intro x _ ne
  simp [Ne.symm ne]

variable [Fintype V]

theorem mass_totals (xs : List (Shipment V)) (u : V) :
    (outgoing xs).1 u = ∑ v, shipments xs u v ∧
    (incoming xs).1 u = ∑ v, shipments xs v u := by
  simp only [outgoing,incoming,COO.scatter_spec]
  induction xs with
  | nil => simp [shipments]
  | cons e xs ih =>
    simp only [List.map_cons,List.sum_cons,ih.1,ih.2,shipments,List.foldr_cons,
      augment,sum_add_distrib,ite_and]
    simp [eq_comm,add_comm]

theorem stream_total (A : Finset V) (d : V → ℝ) (xs : List (Shipment V))
    {u : V} (hu : u ∈ A) (v : V) :
    COO.total (projectionStream A d xs) u v =
      coefficients d (completeMatching d (shipments xs)) u v := by
  have add (a b : List (Shipment V)) :
      COO.total (a ++ b) u v = COO.total a u v + COO.total b u v := by simp [COO.total]
  unfold projectionStream
  rw [scale_total,add,add,reverse_total,shipment_total,shipment_total,diag_total A _ hu]
  rw [(mass_totals xs u).1,(mass_totals xs u).2]
  unfold coefficients completeMatching
  split <;> ring

theorem stream_product {A U : Finset V} {d : V → ℝ} (xs : List (Shipment V))
    (sub : U ⊆ A) (h : Coupling (masked U d) (completeMatching (masked U d) (shipments xs)))
    (x : V → ℝ) :
    (COO.ofStream A A (projectionStream A (masked U d) xs)).matrix.mulVec (COO.pack A x) =
      COO.pack A (average (masked U d) (completeMatching (masked U d) (shipments xs)) x) := by
  rw [COO.ofStream_mul]
  · funext i
    simp only [COO.pack,stream_total A _ _ (A.equivFin.symm i).property,h.apply]
  intro u hu v nz
  rw [stream_total _ _ _ hu] at nz
  by_cases eq : u = v
  · exact eq ▸ hu
  exact (coupling_support h sub (u := u) (v := v)
    (by intro z; simp [coefficients,z,eq] at nz)).2

omit [Fintype V] in
theorem stream_size (A : Finset V) (d : V → ℝ) (xs : List (Shipment V)) :
    (COO.restrictStream A A (projectionStream A d xs)).length ≤ A.card + 2*xs.length := by
  apply (COO.stream_length ..).trans
  simp [projectionStream]; omega


variable {E : Type} [Fintype E] {G : Network V E} {P : V → V}
    {A W U : Finset V} {φ ε : ℝ} {p : V → ℝ} {K : V → V → ℝ}

theorem Response.stream_operator (r : G.Response P A W U φ ε p K) (sub : W ⊆ A) :
    ∃ z, z ≤ 3*A.card + 2*(live (G.induced A).cap).card ∧
      ∃ F : COO A.card A.card z, ∀ x : V → ℝ,
        F.matrix.mulVec (COO.pack A x) =
          COO.pack A (average (masked U (G.rootWeight P A)) K x) := by
  obtain ⟨xs,bound,rfl⟩ := r.stream
  let d := masked U (G.rootWeight P A)
  exact ⟨_,(stream_size A d xs).trans (by omega),
    COO.ofStream A A (projectionStream A d xs),stream_product xs (r.subset.trans sub) r.joint⟩

end GraphAlgorithms.Congestion.Network

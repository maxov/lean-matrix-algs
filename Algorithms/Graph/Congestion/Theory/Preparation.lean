import Algorithms.Graph.Congestion.Theory.Incidences
import Algorithms.Matrix.Sparse.Theory.Scatter

/-! Compute boundary degrees from the two local incidence streams,
then scatter the full degrees by label to form cut capacities.
Loops emit zeros and parallel edges remain separate records. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms
variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)
  (P : V → V) (A : Finset V)

def localEdges (endpt : E → V) (A : Finset V) := univ.filter fun i => endpt i ∈ A

def boundaryValue (e : E) :=
  if P (G.src e) = P (G.dst e) then 0 else G.cap e

def degreeTable (v : V) :=
  let w := G.boundaryValue P
  (COO.scatter (localEdges G.src A).toList G.src w).1 v +
    (COO.scatter (localEdges G.dst A).toList G.dst w).1 v

theorem degreeTable_eq {v : V} (m : v ∈ A) :
    G.degreeTable P A v = G.degree P v := by
  classical
  have eq (p : E → V) : (localEdges p A).filter (fun i => p i = v) =
      univ.filter (fun i => p i = v) := by
    ext i
    simp only [mem_filter,localEdges,mem_univ,true_and]
    exact and_iff_right_of_imp fun h => h.symm ▸ m
  simp only [degreeTable,COO.scatter_finset,eq,sum_filter,← sum_add_distrib,degree]
  apply sum_congr rfl
  intro i _
  by_cases same : P (G.src i) = P (G.dst i)
  · simp [boundaryValue,same]
  by_cases x : G.src i = v <;> by_cases y : G.dst i = v
  · exact (same (by rw [x,y])).elim
  all_goals simp [column,boundaryValue,x,y,same]

/-- Only local incidence records are used, even though the boundary
weight is defined by a partition of the entire graph. -/
theorem root_table {v : V} (m : v ∈ A) :
    G.degreeTable (refineBy P (label fun x => decide (x ∈ A))) A v = G.rootWeight P A v :=
  G.degreeTable_eq _ _ m

theorem supply_table (R : Finset V) (v : V) :
    (if v ∈ A \ R then
      (G.induced A).degreeTable (label fun x => decide (x ∈ R)) A v else 0) =
      G.trimSupply A R v := by
  unfold trimSupply
  split
  next m => exact (G.induced A).degreeTable_eq _ _ (mem_sdiff.mp m).1
  rfl

variable [Fintype V]

def cutTable := COO.scatter univ.toList P (G.degreeTable P univ)

theorem cutTable_eq (x : V) : (G.cutTable P).1 x = G.cut (block P x) := by
  rw [cutTable,COO.scatter_finset,← G.block_degree P x]
  exact sum_congr rfl fun v _ => G.degreeTable_eq P _ (mem_univ v)

/-- Substitute the prepared tables into the pruning scan, including
the test for capacities of the original blocks before restriction. -/
theorem prune_prepared (ps : List (V → V)) (R : Finset V) (φ κ : ℝ) :
    pruneMeter A (fun v => if v ∈ A \ R then
      (G.induced A).degreeTable (label fun x => decide (x ∈ R)) A v else 0)
      (threshold φ κ) (fun Q => (G.cutTable Q).1) (levels id ps) =
    G.pruneScan ps A R φ κ := by
  have eq (Q : V → V) : (G.cutTable Q).1 = fun x => G.cut (block Q x) :=
    funext (G.cutTable_eq Q)
  rw [funext (G.supply_table A R),funext eq]
  rfl

end GraphAlgorithms.Congestion.Network

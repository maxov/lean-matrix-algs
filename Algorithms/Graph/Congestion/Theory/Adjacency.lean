import Algorithms.Foundations.Sequence.BucketSum
import Algorithms.Graph.Congestion.Theory.Incidences

/-! Store one incidence at each endpoint, including both copies of a
loop. Reading one vertex's list computes the degree for any partition.
An entry involves only the other endpoint and the original capacity. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset RAMLib.Sequence
variable {V E : Type} (G : Network V E)

def endpoint : E ⊕ E → V := Sum.elim G.src G.dst
def neighbor : E ⊕ E → V := Sum.elim G.dst G.src
def capacityAt : E ⊕ E → ℝ := Sum.elim G.cap G.cap

def Adjacency (q : Buckets V (E ⊕ E)) := q.Stores (fun _ => True) G.endpoint

variable {G} [DecidableEq V] [Fintype E] {q : Buckets V (E ⊕ E)}

theorem Adjacency.count (h : G.Adjacency q) (v : V) :
    1+(q v).length = G.records v := by
  have eq := Buckets.Stores.sum h v (fun _ => (1 : ℕ))
  rw [Fintype.sum_sum_type,← sum_add_distrib] at eq
  simpa [records,endpoint] using eq

theorem Adjacency.degree (h : G.Adjacency q) (P : V → V) (v : V) :
    ((q v).map (fun i => if P v = P (G.neighbor i) then 0 else G.capacityAt i)).sum =
      G.degree P v := by
  rw [Buckets.Stores.sum h,Fintype.sum_sum_type,← sum_add_distrib,Network.degree]
  apply sum_congr rfl
  intro i _
  by_cases left : G.src i = v <;> by_cases right : G.dst i = v <;>
    simp [endpoint,neighbor,capacityAt,left,right,column,eq_comm]

theorem Adjacency.root (h : G.Adjacency q) (P : V → V) {A : Finset V} {v : V} (hv : v ∈ A) :
    ((q v).map (fun i => if P v = P (G.neighbor i) ∧ G.neighbor i ∈ A then 0
      else G.capacityAt i)).sum = G.rootWeight P A v := by
  rw [rootWeight,← h.degree]
  simp [refine_eq,label_eq,hv]

end GraphAlgorithms.Congestion.Network

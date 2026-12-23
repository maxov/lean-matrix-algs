import Algorithms.Graph.Connectivity.Theory.Adjacency
import Algorithms.Foundations.Sequence.Closure

/-! Explore the component of one root using only edges strictly heavier
than a threshold. Each search uses at most 1 + 2m discovery tickets. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset RAMLib.Sequence
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (G : Network V E)

def above (t : ℝ) (v : V) :=
  ((G.adjacency v).filter (fun a => decide (t < G.cap a.1))).map G.child

def componentAbove (r : V) (t : ℝ) :=
  closure (G.above t) (1+2*Fintype.card E) [r]

theorem above_budget (r : V) (t : ℝ) :
    (discovery (G.above t)).budget ∅ [r] ≤ 1+2*Fintype.card E := by
  simp only [Search.budget,List.length_singleton,compl_empty,discovery,above,List.length_map]
  rw [← G.adjacency_spec.2]
  exact Nat.add_le_add_left (sum_le_sum (fun _ _ => List.length_filter_le ..)) _

theorem componentAbove_spec (r : V) (t : ℝ) :
    let S := G.componentAbove r t
    r ∈ S ∧ (∀ e, t < G.cap e → (G.src e ∈ S ↔ G.dst e ∈ S)) ∧
    ∀ p : V → Prop, (∀ e, t < G.cap e → (p (G.src e) ↔ p (G.dst e))) →
      ∀ v ∈ S, p r ↔ p v := by
  obtain ⟨seed,closed,least⟩ := closure_spec _ (G.above_budget r t)
  have adjacent (a : E × Bool) (hi : t < G.cap a.1) : G.child a ∈ G.above t (G.parent a) :=
    List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨(G.adjacency_spec.1 _ _).mpr rfl,decide_eq_true hi⟩,rfl⟩
  refine ⟨seed r (.head _),fun e hi => ⟨fun h => closed _ h _ (adjacent (e,true) hi),
    fun h => closed _ h _ (adjacent (e,false) hi)⟩,?_⟩
  intro p same
  apply least (fun v => p r ↔ p v) (by simp)
  intro u hu v hv
  obtain ⟨⟨e,b⟩,m,rfl⟩ := List.mem_map.mp hv
  obtain ⟨mem,hi⟩ := List.mem_filter.mp m
  rw [← (G.adjacency_spec.1 _ _).mp mem] at hu
  have h := same e (of_decide_eq_true hi)
  cases b
  · exact hu.trans h.symm
  exact hu.trans h

end GraphAlgorithms.Congestion.Network

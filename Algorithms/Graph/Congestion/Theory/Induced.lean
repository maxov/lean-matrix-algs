import Algorithms.Graph.Congestion.Theory.Hierarchy
import Algorithms.Graph.Congestion.Theory.Change

/-! Induced instances with fixed edge indices. Inactive edges have zero
capacity. This preserves labels for lifting flows back to the full graph. -/

noncomputable section
namespace GraphAlgorithms.Congestion

theorem finer_last {V : Type} {P R : V → V} {ps : List (V → V)}
    (h : R ∈ levels P ps) : Finer R (last P ps) := by
  induction ps generalizing P R with
  | nil =>
    simp [levels] at h
    subst R
    exact fun _ _ h => h
  | cons Q qs ih =>
    rw [levels,List.mem_cons] at h
    rcases h with rfl | h
    · intro x y eq
      exact ih (common_mem Q qs) x y ((refine_eq _ _ x y).mp eq).2
    exact ih h

namespace Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

def induced (A : Finset V) : Network V E where
  src := G.src
  dst := G.dst
  cap e := if G.src e ∈ A ∧ G.dst e ∈ A then G.cap e else 0
  nonneg e := by split; exacts [G.nonneg e,le_rfl]

def restrictFlow (A : Finset V) (f : E → ℝ) (e : E) :=
  if G.src e ∈ A ∧ G.dst e ∈ A then f e else 0

theorem induced_cut (A S : Finset V) :
    (G.induced A).cut (S ∩ A) ≤ G.cut S := by
  apply sum_le_sum
  intro e _
  by_cases h : G.src e ∈ A ∧ G.dst e ∈ A
  · simp [induced,cross,h.1,h.2]
  simp only [induced,ite_eq_right h,mul_zero]
  exact mul_nonneg (abs_nonneg _) (G.nonneg _)

theorem incident_cut (A S : Finset V) :
    ∑ v ∈ S ∩ A, G.incident A v ≤ G.cut (S ∩ A) := by
  rw [incident,degree_sum]
  apply sum_le_sum
  intro e _
  have := G.nonneg e
  by_cases h : G.src e ∈ A <;> by_cases h' : G.dst e ∈ A <;>
    simp [label_eq, h,h',cross] <;> split_ifs <;> simp [this]

theorem induced_net (A : Finset V) (f : E → ℝ) {v : V} (hv : v ∈ A) :
    (G.induced A).net (G.restrictFlow A f) v =
      G.net (G.internal (label fun x => decide (x ∈ A)) f) v := by
  apply sum_congr rfl
  intro e _
  by_cases h : G.src e ∈ A <;> by_cases h' : G.dst e ∈ A <;>
    simp [induced,internal,restrictFlow,column,label_eq,h,h']
  have hs : G.src e ≠ v := by grind
  have ht : G.dst e ≠ v := by grind
  simp [hs,ht]

theorem induced_net_sum (A : Finset V) {f : E → ℝ} {k : ℝ}
    (h : (G.induced A).Bounded f k) :
    ∑ v ∈ A, (G.induced A).net f v = 0 := by
  rw [net_sum]
  apply sum_eq_zero
  intro e _
  by_cases both : G.src e ∈ A ∧ G.dst e ∈ A
  · simp [cross,induced,both.1,both.2]
  have z : f e = 0 := abs_nonpos_iff.mp (by simpa [induced,both] using h e)
  simp [z]

variable {G} {k : ℝ} {f : E → ℝ}

omit [Fintype E] in
theorem Bounded.induced (h : G.Bounded f k) (A : Finset V) :
    (G.induced A).Bounded (G.restrictFlow A f) k := by
  intro e
  unfold restrictFlow
  split
  next he => simpa [Network.induced,he] using h e
  next he => simp [Network.induced,he]

omit [Fintype E] in
theorem Bounded.lift (A : Finset V) (h : (G.induced A).Bounded f k) (hk : 0 ≤ k) :
    G.Bounded f k := by
  intro e
  apply (h e).trans
  apply mul_le_mul_of_nonneg_left _ hk
  simp only [Network.induced]
  split; exacts [le_rfl, G.nonneg e]

variable [Fintype V] {ps : List (V → V)}

/-- Degree budget for the new vertex x of Definition 5.3. -/
def rootWeight (G : Network V E) (P : V → V) (A : Finset V) :=
  G.degree (refineBy P (label fun x => decide (x ∈ A)))

omit [Fintype V] in
theorem root_bounds (G : Network V E) (P : V → V) (A : Finset V) (v : V) :
    G.degree P v ≤ G.rootWeight P A v ∧ G.incident A v ≤ G.rootWeight P A v :=
  ⟨G.degree_mono (fun x y h => ((refine_eq _ _ x y).mp h).1) v,
   G.degree_mono (fun x y h => ((refine_eq _ _ x y).mp h).2) v⟩

theorem root_sum (G : Network V E) {R : V → V} (h : R ∈ levels id ps)
    (x : V) (A : Finset V) :
    ∑ v ∈ block R x ∩ A, G.rootWeight (last id ps) A v ≤
      G.cut (block R x) + G.cut (block R x ∩ A) := by
  refine le_trans (sum_le_sum fun v _ => G.degree_refine _ _ v) ?_
  rw [sum_add_distrib]
  refine add_le_add ?_ (G.incident_cut A (block R x))
  rw [← G.block_degree]
  exact (sum_le_sum fun v _ => G.degree_mono (finer_last h) v).trans
    (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun v _ _ => G.degree_nonneg _ v))

end Network
end GraphAlgorithms.Congestion

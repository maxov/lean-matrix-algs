import Algorithms.Graph.Congestion.Theory.Laminar

/-! Accounting for the source term in Appendix B. Enlarging R by the
pruned vertices charges their cut and vertex volume against the drop
in supply. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

theorem trimSupply_nonneg (A R : Finset V) (v : V) : 0 ≤ G.trimSupply A R v := by
  unfold trimSupply
  split
  · exact incident_nonneg _ _ _
  exact le_rfl

theorem incident_union (R D : Finset V) (v : V) :
    G.incident (R ∪ D) v ≤ G.incident R v + G.incident D v := by
  unfold incident degree
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have nn := mul_nonneg (abs_nonneg (G.column e v)) (G.nonneg e)
  simp only [label_eq,decide_eq_decide,mem_union]
  split_ifs <;> grind

theorem induced_incident (A D : Finset V) (v : V) :
    (G.induced A).incident (D ∩ A) v ≤ G.incident D v := by
  apply sum_le_sum
  intro e _
  by_cases h : G.src e ∈ A ∧ G.dst e ∈ A
  · simp [induced,column,label_eq,h.1,h.2]
  simp only [induced,ite_eq_right h,mul_zero,ite_self]
  split
  · exact le_rfl
  exact mul_nonneg (abs_nonneg _) (G.nonneg e)

theorem trimSupply_le (A R D : Finset V) (v : V) :
    G.trimSupply A (R ∪ D ∩ A) v ≤ G.remaining (G.trimSupply A R) D v := by
  by_cases hv : v ∈ A \ (R ∪ D ∩ A)
  · have a := (mem_sdiff.mp hv).1
    have b : v ∉ R := by grind
    have c : v ∉ D := by grind
    simp only [trimSupply,ite_eq_left hv,remaining,ite_eq_right c,ite_eq_left (mem_sdiff.mpr ⟨a,b⟩)]
    exact ((G.induced A).incident_union R (D ∩ A) v).trans
      (add_le_add_right (G.induced_incident A D v) _)
  rw [trimSupply,ite_eq_right hv,remaining]
  split
  · exact le_rfl
  exact add_nonneg (G.trimSupply_nonneg _ _ _) (G.incident_nonneg _ _)

theorem trimSupply_sum (A R : Finset V) :
    (∑ v ∈ A, G.trimSupply A R v) = (G.induced A).cut R := by
  unfold trimSupply
  rw [sum_ite_mem,inter_eq_right.mpr sdiff_subset,incident,degree_sum,cut]
  apply sum_congr rfl
  intro e _
  by_cases a : G.src e ∈ A <;> by_cases b : G.dst e ∈ A <;>
    by_cases s : G.src e ∈ R <;> by_cases t : G.dst e ∈ R <;>
    simp [induced,cross,label_eq,a,b,s,t]

variable [Fintype V]

theorem trimSupply_total (A R : Finset V) :
    ∑ v, G.trimSupply A R v = (G.induced A).cut R := by
  rw [← G.trimSupply_sum]
  symm
  apply sum_subset (subset_univ _)
  intro v _ hv
  simp [trimSupply,hv]

def threshold (φ κ : ℝ) := 3 + 6 * φ * (κ + 2)

def removed (A R : Finset V) (φ κ : ℝ) (ps : List (V → V)) :=
  G.prune (G.trimSupply A R) (threshold φ κ) ps ∩ A

variable {G} {ps : List (V → V)} {κ φ : ℝ} {A : Finset V}

theorem BoundaryFlow.savings (flow : G.BoundaryFlow (last id ps) A κ)
    (hp : 0 ≤ φ) (R : Finset V) :
    let U := G.removed A R φ κ (levels id ps)
    (G.induced A).cut (R ∪ U) + (G.induced A).cut U +
      6*φ * (∑ v ∈ U, G.rootWeight (last id ps) A v) ≤ (G.induced A).cut R := by
  let d := G.rootWeight (last id ps) A
  let u := fun v => if v ∈ A then 6*φ*d v else 0
  let D := G.prune (G.trimSupply A R) (threshold φ κ) (levels id ps)
  have eq (S : Finset V) : ∑ v ∈ S, u v = 6*φ * ∑ v ∈ S ∩ A, d v := by
    unfold u
    rw [sum_ite_mem, mul_sum]
  have nn (v : V) : 0 ≤ u v := by
    have hn : 0 ≤ d v := G.degree_nonneg _ v
    unfold u
    split <;> positivity
  have cost (P) (h : P ∈ levels id ps) (x) :
      ∑ v ∈ block P x, u v ≤ (threshold φ κ - 3) * G.cut (block P x) := by
    rw [eq,threshold,add_sub_cancel_left,mul_assoc (6*φ)]
    exact mul_le_mul_of_nonneg_left (flow.local_bounds h x).2 (by positivity)
  have b := G.prune_total (G.trimSupply A R) u nn _ _ cost
  dsimp only at b ⊢
  rw [eq,trimSupply_total] at b
  have sub := sum_le_sum (s := univ) fun v _ => G.trimSupply_le A R D v
  rw [trimSupply_total] at sub
  exact le_trans (add_le_add_left (add_le_add sub (G.induced_cut A D)) _) b

end GraphAlgorithms.Congestion.Network

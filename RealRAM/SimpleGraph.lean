import RealRAM.Graph
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

namespace RealRAM.Graph
open Matrix Finset
noncomputable section

variable {n m : ℕ} (G : Graph n m)

/-- Total weight in both orientations. A loop counts twice, also in degree. -/
def adjacency : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
  ∑ e, ((if i = G.src e then G.weight e else 0) * (if j = G.dst e then 1 else 0) +
        (if i = G.dst e then G.weight e else 0) * (if j = G.src e then 1 else 0))

theorem degree_eq (i : Fin n) : G.degree i = ∑ j, G.adjacency i j := by
  simp only [adjacency, of_apply]
  rw [sum_comm]
  simp [degree, gather, Pi.add_apply, sum_add_distrib, mul_ite]

theorem adjacency_nonneg (i j : Fin n) : 0 ≤ G.adjacency i j := by
  unfold Graph.adjacency
  rw [of_apply]
  apply sum_nonneg
  intro e _
  have := G.nonneg e
  split_ifs <;> positivity

theorem degree_nonneg (i : Fin n) : 0 ≤ G.degree i := by
  rw [G.degree_eq]
  exact sum_nonneg fun _ _ => adjacency_nonneg G _ _

theorem lap_eq : G.lap = diagonal G.degree - G.adjacency := by
  ext i j
  rw [lap, Matrix.mul_apply, Matrix.sub_apply, diagonal_apply]
  simp only [Matrix.transpose_apply, diagonal_mul, incidence, of_apply, degree,
    Pi.add_apply, gather, adjacency, ← sum_add_distrib]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> ring
  · rw [ite_eq_right he, zero_sub, ← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro e _
    split_ifs <;> first | ring1 | grind

/-- The representation condition only mentions adjacency weights. -/
theorem simple_lap (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (lists : G.adjacency = H.adjMatrix ℝ) : G.lap = H.lapMatrix ℝ := by
  have d : G.degree = fun i => (H.degree i : ℝ) := by
    funext i
    rw [G.degree_eq, lists, H.degree_eq_sum_if_adj]
    simp [SimpleGraph.adjMatrix_apply]
  rw [G.lap_eq, lists, d]
  rfl

theorem simple_spec (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (lists : G.adjacency = H.adjMatrix ℝ) (s : Memory) (x : Vec n) (hg : G.Stored s)
    (hx : Holds 1 x s) :
    Hoare (applyLap 1 2) (· = s)
      (fun t => ScalarFrame 2 s t ∧ Holds 2 (H.lapMatrix ℝ *ᵥ x) t) (lapTime n m) := by
  rw [← G.simple_lap H lists]
  exact lap_spec hg (by decide) (by decide) hx

end
end RealRAM.Graph

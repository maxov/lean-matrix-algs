import Algorithms.Graph.Congestion.Theory.Decompose

/-! Endpoint matching extracted from a capacitated transshipment. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (G : Network V E)

def bit (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

/-- An oriented fractional matching, with a simultaneous guarantee
on every cut in the host graph. -/
structure Matching (M : V → V → ℝ) (b w : V → ℝ) (k : ℝ) : Prop where
  pos : ∀ u v, 0 ≤ M u v
  row : ∀ u, ∑ v, M u v = b u
  col : ∀ v, ∑ u, M u v ≤ w v
  crosses : ∀ S, ∑ u, ∑ v, M u v * |bit S u - bit S v| ≤ k * G.cut S

variable {G} {b w : V → ℝ} {k : ℝ}

theorem Absorbs.matching (h : G.Absorbs b w k) (hb : ∀ v, 0 ≤ b v) :
    ∃ M, G.Matching M b w k := by
  obtain ⟨r,hr,f,eq,hf⟩ := h
  obtain ⟨j,M,pos,cap,load,div⟩ := decompose_aux (G := G) (f := f) univ hb
    (fun v => (hr v).1) (by simpa using eq)
  have row (u : V) : ∑ v, M u v = b u := by
    have := G.net_total (j u)
    simp only [div u (mem_univ _),sum_sub_distrib] at this
    simpa using (sub_eq_zero.mp this).symm
  refine ⟨M,pos,row,fun v => (cap v).trans (hr v).2,?_⟩
  intro S
  have cost (u : V) : ∑ v, M u v * |bit S u - bit S v| ≤
      ∑ e, |G.cross S e| * |j u e| := by
    have cut : (∑ v ∈ S, G.net (j u) v) =
        ∑ v, M u v * (bit S u - bit S v) := by
      simp only [div u (mem_univ _),sum_sub_distrib,mul_sub,← sum_mul,row]
      simp [bit,mul_ite]
    have c : ∑ v, M u v * |bit S u - bit S v| = |∑ v ∈ S, G.net (j u) v| := by
      rw [cut]
      by_cases hx : u ∈ S
      · have nn (v : V) : 0 ≤ bit S u - bit S v := by
          by_cases hv : v ∈ S <;> simp [bit,hx,hv]
        simp_rw [abs_of_nonneg (nn _)]
        exact (abs_of_nonneg (sum_nonneg fun v _ => mul_nonneg (pos u v) (nn v))).symm
      have np (v : V) : bit S u - bit S v ≤ 0 := by
        by_cases hv : v ∈ S <;> simp [bit,hx,hv]
      simp_rw [abs_of_nonpos (np _),mul_neg,sum_neg_distrib]
      exact (abs_of_nonpos (sum_nonpos fun v _ =>
        mul_nonpos_of_nonneg_of_nonpos (pos u v) (np v))).symm
    rw [c,net_sum]
    simpa only [abs_mul] using abs_sum_le_sum_abs (fun e => G.cross S e * j u e) univ
  apply (sum_le_sum (s := univ) (fun u _ => cost u)).trans
  rw [sum_comm,cut,mul_sum]
  apply sum_le_sum
  intro e _
  rw [← mul_sum,mul_left_comm k]
  exact mul_le_mul_of_nonneg_left ((load e).trans (hf e)) (abs_nonneg _)

end GraphAlgorithms.Congestion.Network

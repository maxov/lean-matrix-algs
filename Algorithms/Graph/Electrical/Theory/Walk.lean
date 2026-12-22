import Algorithms.Graph.Electrical.Theory
import Mathlib.Algebra.BigOperators.Field
import Algorithms.Graph.Basic.Theory.Simple
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp

/-! First-event semantics of the stopped walk. The finite-horizon law
counts paths that have stopped by the given number of events. Its missing
mass goes to zero, and each endpoint probability converges to P. -/
namespace GraphAlgorithms.Electrical
open MatrixAlgorithms (Vec)
open Matrix Finset Filter Topology
noncomputable section

variable {n m : ℕ} (G : Graph n m)

/-- At i the stopping clock has rate one. -/
def stop (i : Fin n) := 1 / (1 + G.degree i)

/-- Parallel edges are added. A self-loop is a transition back to i. -/
def jump (i j : Fin n) := G.adjacency i j / (1 + G.degree i)

theorem stop_pos (i : Fin n) : 0 < stop G i := by
  have := G.degree_nonneg i
  unfold stop
  positivity

theorem jump_nonneg (i j : Fin n) : 0 ≤ jump G i j := by
  have := G.degree_nonneg i
  exact div_nonneg (G.adjacency_nonneg _ _) (by positivity)

theorem event_sum (i : Fin n) : stop G i + ∑ j, jump G i j = 1 := by
  have := G.degree_nonneg i
  unfold stop jump
  rw [← sum_div, ← add_div, ← G.degree_eq, div_self (by positivity)]

/-- Probability of stopping at z from i within k events. -/
def stopped : ℕ → Fin n → Fin n → ℝ
  | 0, _, _ => 0
  | k+1, i, z => (if i = z then stop G i else 0) + ∑ j, jump G i j * stopped k j z

theorem first_event (i z : Fin n) :
    P G i z = (if i = z then stop G i else 0) + ∑ j, jump G i j * P G j z := by
  have he : ((1 + G.lap) * P G) i z = (1 : Matrix (Fin n) (Fin n) ℝ) i z := by
    rw [P, mul_nonsing_inv _ (shift_unit G)]
  rw [G.lap_eq, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul,
    Matrix.add_apply, Matrix.sub_apply, diagonal_mul, Matrix.mul_apply, Matrix.one_apply] at he
  have h : 0 < 1 + G.degree i := by have := G.degree_nonneg i; positivity
  unfold stop jump
  simp_rw [div_mul_eq_mul_div]
  have e : (if i = z then 1 / (1 + G.degree i) else 0) = (if i = z then 1 else 0) / (1 + G.degree i) := by split <;> simp
  rw [← sum_div, e, ← add_div, eq_div_iff h.ne']
  linarith

/-- A uniform upper bound on the chance of continuing from any vertex. -/
def continuation := 1 - 1 / (1 + ∑ i, G.degree i)

theorem continuation_bounds : 0 ≤ continuation G ∧ continuation G < 1 := by
  have h : 0 ≤ ∑ i, G.degree i := sum_nonneg fun _ _ => G.degree_nonneg _
  unfold continuation
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  · exact sub_lt_self _ (by positivity)

theorem jump_sum_le (i : Fin n) : ∑ j, jump G i j ≤ continuation G := by
  have hd : G.degree i ≤ ∑ j, G.degree j :=
    single_le_sum (f := G.degree) (fun j _ => G.degree_nonneg j) (mem_univ i)
  have h : 0 < 1 + G.degree i := by have := G.degree_nonneg i; positivity
  have hs : 1 / (1 + ∑ j, G.degree j) ≤ stop G i :=
    one_div_le_one_div_of_le h (by linarith)
  unfold continuation
  linarith [event_sum G i]

theorem stopped_error (k : ℕ) (i z : Fin n) :
    0 ≤ P G i z - stopped G k i z ∧ P G i z - stopped G k i z ≤ continuation G ^ k := by
  induction k generalizing i with
  | zero =>
    have h := single_le_sum (f := P G i) (fun j _ => nonneg G i j) (mem_univ z)
    rw [row_sum] at h
    simpa [stopped] using And.intro (nonneg G i z) h
  | succ k ih =>
    rw [stopped, first_event G i z, add_sub_add_left_eq_sub, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine ⟨sum_nonneg fun j _ => mul_nonneg (jump_nonneg G i j) (ih j).1, ?_⟩
    calc
      _ ≤ ∑ j, jump G i j * continuation G ^ k :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih j).2 (jump_nonneg G i j)
      _ ≤ _ := by
        rw [← sum_mul, pow_succ']
        exact mul_le_mul_of_nonneg_right (jump_sum_le G i)
          (pow_nonneg (continuation_bounds G).1 k)

/-- The walk's endpoint law is the resolvent, even for isolated vertices. -/
theorem endpoint_law (i z : Fin n) :
    Tendsto (fun k => stopped G k i z) atTop (𝓝 (P G i z)) := by
  have hc := tendsto_pow_atTop_nhds_zero_of_lt_one
    (continuation_bounds G).1 (continuation_bounds G).2
  have hl : Tendsto (fun k : ℕ => P G i z - continuation G ^ k) atTop (𝓝 (P G i z)) :=
    by simpa using (tendsto_const_nhds (x := P G i z)).sub hc
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => sub_le_comm.mp (stopped_error G k i z).2)
    (fun k => sub_nonneg.mp (stopped_error G k i z).1)

theorem eventual_stop (i : Fin n) :
    Tendsto (fun k => ∑ z, stopped G k i z) atTop (𝓝 1) := by
  rw [← row_sum G i]
  exact tendsto_finsetSum _ fun z _ => endpoint_law G i z

end
end GraphAlgorithms.Electrical

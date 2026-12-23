import Algorithms.Graph.FairFlow.Theory.Normalize

/-! Compare the automatic precision of the raw graph program to an
existing bound on graph size and total capacity. -/
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [Fintype V] [Fintype E] {G : Network V E} {b : ℕ}

theorem Input.autoBits_le (h : G.Input b) : G.autoBits ≤ b + 2 := by
  have unit : 1 ≤ G.unitCap := by
    unfold unitCap
    split
    next ne =>
      obtain ⟨e,_,eq⟩ := mem_image.mp ((live G.cap).image G.cap |>.min'_mem (ne.image _))
      rw [← eq]
      exact h.unit e
    exact le_rfl
  have small : ∑ i, G.normalized.cap i ≤ ∑ e, G.cap e := by
    refine le_trans (sum_le_sum (g := fun i : ↥(live G.cap) => G.cap i) ?_) ?_
    · exact fun i _ => div_le_self (G.nonneg _) unit
    rw [sum_coe_sort]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun e _ _ => G.nonneg e)
  have vol : ⌈2 * ∑ i, G.normalized.cap i⌉₊ ≤ 2^b := by
    apply Nat.ceil_le.mpr
    push_cast
    exact (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 2)).trans h.vol.le
  have size : 4 * Fintype.card V ^ 3 ≤ 2^b := by exact_mod_cast h.size
  unfold autoBits
  apply Nat.succ_le_of_lt
  by_cases zero : 4*Fintype.card V^3 + ⌈2 * ∑ i, G.normalized.cap i⌉₊ = 0
  · rw [zero]; simp
  rw [Nat.log2_lt zero,pow_succ 2 (b+1),pow_succ 2 b]
  have := Nat.two_pow_pos b
  omega

end GraphAlgorithms.Congestion.Network

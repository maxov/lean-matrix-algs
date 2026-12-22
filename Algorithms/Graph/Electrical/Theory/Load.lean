import Algorithms.Graph.Electrical.Theory.Cut

/-! The load formula (2). No enumeration of the cuts is part of a program.
The maximizing cut may depend on the edge. -/
namespace GraphAlgorithms.Electrical
open MatrixAlgorithms (Vec)
open Matrix Finset
noncomputable section
variable {n m : ℕ}

def tv (p q : Vec n) : ℝ := (∑ i, |p i - q i|) / 2

def positiveSet (d : Vec n) : Finset (Fin n) := univ.filter fun i => 0 < d i

theorem signed_sum (d : Vec n) (zero : (∑ i, d i) = 0) (S : Finset (Fin n)) :
    2 * ∑ i ∈ S, d i = ∑ i, if i ∈ S then d i else -d i := by
  calc
    _ = 2 * ∑ i ∈ S, d i - ∑ i, d i := by rw [zero, sub_zero]
    _ = _ := by
      have eq : (∑ i ∈ S, d i) = ∑ i, if i ∈ S then d i else 0 := by simp
      rw [eq, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      split <;> ring

theorem cut_distance_le (d : Vec n) (zero : (∑ i, d i) = 0) (S : Finset (Fin n)) :
    |∑ i ∈ S, d i| ≤ (∑ i, |d i|) / 2 := by
  have h := abs_sum_le_sum_abs (fun i => if i ∈ S then d i else -d i) univ
  rw [← signed_sum d zero S, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have eq : ∑ i, |if i ∈ S then d i else -d i| = ∑ i, |d i| := by
    apply sum_congr rfl
    intro i _
    split <;> simp
  rw [eq] at h
  linarith

theorem cut_distance_eq (d : Vec n) (zero : (∑ i, d i) = 0) :
    |∑ i ∈ positiveSet d, d i| = (∑ i, |d i|) / 2 := by
  have h := signed_sum d zero (positiveSet d)
  have eq : (∑ i, if i ∈ positiveSet d then d i else -d i) = ∑ i, |d i| := by
    apply sum_congr rfl
    intro i _
    simp only [positiveSet, mem_filter, mem_univ, true_and]
    split
    · exact (abs_of_pos ‹_›).symm
    · exact (abs_of_nonpos (le_of_not_gt ‹_›)).symm
  rw [eq] at h
  rw [← h, abs_of_nonneg]
  · ring
  · have hn : (0:ℝ) ≤ ∑ i, |d i| := sum_nonneg fun _ _ => abs_nonneg _
    linarith

variable (G : Graph n m)

/-- Capacity c is a separate parameter and need not equal the jump rate. -/
theorem load_formula (e : Fin m) (c : ℝ) (hc : 0 < c) :
    IsGreatest (Set.range (fun S : Finset (Fin n) => |current G S e| / c))
      (G.weight e / c * tv (P G (G.src e)) (P G (G.dst e))) := by
  let d := P G (G.src e) - P G (G.dst e)
  have zero : (∑ i, d i) = 0 := by
    simp only [d, Pi.sub_apply, sum_sub_distrib, row_sum, sub_self]
  have mag (S : Finset (Fin n)) :
      |current G S e| / c = G.weight e / c * |∑ i ∈ S, d i| := by
    rw [current, Graph.flux, hit, hit, ← sum_sub_distrib, abs_mul,
      abs_of_nonneg (G.nonneg e), mul_div_right_comm]
    rfl
  constructor
  · refine ⟨positiveSet d, ?_⟩
    dsimp only
    rw [mag, cut_distance_eq d zero]
    rfl
  · rintro _ ⟨S,rfl⟩
    dsimp only
    rw [mag]
    exact mul_le_mul_of_nonneg_left (cut_distance_le d zero S)
      (div_nonneg (G.nonneg _) hc.le)

end
end GraphAlgorithms.Electrical

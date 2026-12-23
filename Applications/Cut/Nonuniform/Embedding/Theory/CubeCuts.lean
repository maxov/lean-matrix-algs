import Applications.Cut.Nonuniform.Embedding.Theory.Cube
import Applications.Cut.Nonuniform.Rounding.Theory.Sweep

/-! The distortion obstruction on the cube does not give an SDP gap. -/
noncomputable section
open Finset
namespace SC
variable {I : Type} [Fintype I] [DecidableEq I]

theorem hamming_cuts (x y : I → Bool) :
    hamming x y = ∑ i, cut (univ.filter fun z : I → Bool => z i = true) x y := by
  refine sum_congr rfl fun i _ => ?_
  simp only [cut, mem_filter, mem_univ, true_and]
  cases x i <;> cases y i <;> norm_num

theorem hamming_rounding (C D : (I → Bool) → (I → Bool) → ℝ)
    (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y) (hp : 0 < cost D hamming) :
    ∃ i : I, let S := univ.filter fun z : I → Bool => z i = true
             0 < cost D (cut S) ∧ cost C (cut S) / cost D (cut S) ≤ cost C hamming / cost D hamming := by
  let s := fun i : I => univ.filter fun z : I → Bool => z i = true
  have he (W : (I → Bool) → (I → Bool) → ℝ) :
      cost W hamming = ∑ i : I, cost W (cut (s i)) := by
    simp only [cost, hamming_cuts, s, mul_sum]
    rw [sum_comm (f := fun i x => ∑ y, W x y * cut (s i) x y)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  let K := cost C hamming / cost D hamming
  have hK : cost C hamming = K * cost D hamming := (div_mul_cancel₀ _ hp.ne').symm
  change ∃ i, 0 < cost D (cut (s i)) ∧ cost C (cut (s i)) / cost D (cut (s i)) ≤ K
  rw [he D] at hp
  rw [he C, he D] at hK
  obtain ⟨i, hi, h⟩ := select_ratio
    (fun i => cost_nonneg hc (cut_nonneg (s i)))
    (fun i => cost_nonneg hw (cut_nonneg (s i))) hp hK.le
  exact ⟨i, hi, (div_le_iff₀ hi).mpr h⟩

end SC

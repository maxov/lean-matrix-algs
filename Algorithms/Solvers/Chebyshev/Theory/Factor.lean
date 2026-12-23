import Algorithms.Solvers.Chebyshev.Theory.Stopping
import Algorithms.Solvers.Factorization.Theory.Action

/-!
# Chebyshev iteration with an existing sparse factor

The same compatibility certificate used by Richardson gives the spectral
interval [1/3,1]. This includes zero pivots when the transformed residual
vanishes in those coordinates.
-/
namespace MatrixAlgorithms.SparseFactor
open Matrix Finset Chebyshev
noncomputable section
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ops : List (Edit n)} {d : Vec n}

private theorem action_pairing (good : Compatible ops d A) (x y : Vec n) :
    dotProduct (A *ᵥ x) (action ops d (A *ᵥ y)) =
      ∑ i, d i * (divide d (run ops (A *ᵥ x)) i * divide d (run ops (A *ᵥ y)) i) :=
  good.pairing x _

/-- The sparse correction is self-adjoint on im A. The lower spectral
bound follows by completing squares in the factor coordinates. -/
theorem Compatible.spectrum (good : Compatible ops d A) (symm : Aᵀ = A) :
    Spectrum A.mulVecLin (action ops d) (1 / 3) 1 := by
  have swap (x y : Vec n) : dotProduct (A *ᵥ x) y = dotProduct (A *ᵥ y) x := by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, symm]
  refine ⟨by norm_num, by norm_num, swap, ?_, ?_, ?_⟩
  · intro x y
    rw [mulVecLin_apply, mulVecLin_apply, action_pairing good, action_pairing good]
    apply sum_congr rfl
    intro i _
    rw [mul_comm (divide d _ i)]
  · intro x
    rw [mulVecLin_apply, dotProduct_comm]
    exact good.nonneg x
  intro x
  rw [mulVecLin_apply, dotProduct_comm (A *ᵥ x) x, one_mul]
  exact ⟨(good.correction_bounds symm x).1, (good.correction_bounds symm x).2.1⟩

private theorem factor_rate (p k : ℕ) (hk : 9 * (p + 1) ≤ 17 * k) :
    2 * ratio (1 / 3) 1 ^ k ≤ (1 / 2 : ℝ) ^ p := by
  have hn : 0 ≤ ratio (1 / 3) 1 := ratio_nonneg (by norm_num) (by norm_num)
  have small : ratio (1 / 3) 1 ≤ 27 / 100 := by
    unfold ratio
    norm_num
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have power : ratio (1 / 3) 1 ^ 9 ≤ (1 / 2 : ℝ) ^ 17 :=
    (pow_le_pow_left₀ hn small 9).trans (by norm_num)
  have h : ratio (1 / 3) 1 ^ k ≤ (1 / 2 : ℝ) ^ (p+1) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (9 : ℕ) ≠ 0)).mp
    rw [pow_right_comm, pow_right_comm (1 / 2 : ℝ) (p+1) 9]
    apply (pow_le_pow_left₀ (pow_nonneg hn 9) power k).trans
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  rw [pow_succ] at h
  linarith only [h]

/-- The runtime stopping test cannot take more than nine calls per
seventeen additional bits, rounded up and including the leading factor two. -/
theorem stopIndex_factor {ε : ℝ} (he : 0 < ε) {p : ℕ} (target : (1/2:ℝ)^p ≤ ε) :
    stopIndex (m := (1/3:ℝ)) (M := 1) (by norm_num) (by norm_num) he ≤
      (9 * (p + 1) + 16) / 17 :=
  stopIndex_le_of_ratio _ _ he ((factor_rate _ _ (by omega)).trans target)

/-- A dyadic schedule using integer arithmetic. For p requested bits of
relative energy-norm accuracy, k = (9(p+1)+16)/17 rounded down suffices.
Only operator queries are counted. -/
theorem Compatible.accelerated (good : Compatible ops d A) (symm : Aᵀ = A)
    {b z : Vec n} (x : Vec n) (sol : A *ᵥ z = b)
    {p k : ℕ} (hk : 9 * (p + 1) ≤ 17 * k) :
    Real.sqrt (quad A (solve A.mulVecLin (action ops d) b x (1 / 3 : ℝ) 1 k - z)) ≤
      (1 / 2 : ℝ) ^ p * Real.sqrt (quad A (x-z)) := by
  have eq (v : Vec n) : quad A v = energy A.mulVecLin v := dotProduct_comm _ _
  rw [eq, eq]
  apply ((good.spectrum symm).geometric x (z := z) sol k).trans
  exact mul_le_mul_of_nonneg_right (factor_rate p k hk) (Real.sqrt_nonneg _)

end
end MatrixAlgorithms.SparseFactor

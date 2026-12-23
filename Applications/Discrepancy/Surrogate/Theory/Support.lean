import Applications.Discrepancy.Surrogate.Theory.Pieces

/-!
# Rationality of the support projection

Write B for the input, Q for the support projection, and R for the
spectral reciprocal with value zero on the kernel. Then BQ = QB = B and
BR = RB = Q. In particular the linear system BX = B, X = BY determines
X uniquely. With Gaussian rational data it therefore has a Gaussian
rational value of X.

We prove descent of the solution by applying a rational-linear retraction
of the scalars entrywise. This is an existence argument. The retraction is
not used as a computational procedure.
-/

namespace MatrixDiscrepancy.Binomial
open Matrix Clip

variable {δ : Type} [Fintype δ] [DecidableEq δ]
noncomputable section

private theorem rational_retraction :
    ∃ π : ℝ →ₗ[ℚ] ℚ, ∀ a : ℚ, π (a : ℝ) = a := by
  let L := Algebra.linearMap ℚ ℝ
  have hL : Function.Injective L := Rat.cast_injective
  obtain ⟨π, hπ⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hL)
  refine ⟨π, fun a => ?_⟩
  exact DFunLike.congr_fun hπ a

private def project (π : ℝ →ₗ[ℚ] ℚ) : ℂ →+ ℂ where
  toFun z := ⟨(π z.re : ℝ), (π z.im : ℝ)⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' z w := by apply Complex.ext <;> simp

private theorem project_fixed (π : ℝ →ₗ[ℚ] ℚ) (hπ : ∀ a : ℚ, π (a : ℝ) = a)
    {z : ℂ} (hz : z ∈ gaussianRat) : project π z = z := by
  obtain ⟨a, b, ha, hb⟩ := hz
  apply Complex.ext
  · change (π z.re : ℝ) = z.re
    rw [ha, hπ]
  · change (π z.im : ℝ) = z.im
    rw [hb, hπ]

private theorem project_mul (π : ℝ →ₗ[ℚ] ℚ) {z : ℂ} (hz : z ∈ gaussianRat)
    (w : ℂ) : project π (z * w) = z * project π w := by
  obtain ⟨a, b, ha, hb⟩ := hz
  have hh (c : ℚ) (t : ℝ) : π ((c : ℝ) * t) = c * π t := by
    rw [← Rat.smul_def, map_smul, smul_eq_mul]
  apply Complex.ext
  · change (π (z*w).re : ℝ) = z.re * (π w.re : ℝ) - z.im * (π w.im : ℝ)
    rw [Complex.mul_re, ha, hb, map_sub, hh, hh, Rat.cast_sub, Rat.cast_mul, Rat.cast_mul]
  · change (π (z*w).im : ℝ) = z.re * (π w.im : ℝ) + z.im * (π w.re : ℝ)
    rw [Complex.mul_im, ha, hb, map_add, hh, hh, Rat.cast_add, Rat.cast_mul, Rat.cast_mul]

omit [DecidableEq δ] in
private theorem project_product (π : ℝ →ₗ[ℚ] ℚ) {B : Matrix δ δ ℂ}
    (hB : ∀ i j, B i j ∈ gaussianRat) (X : Matrix δ δ ℂ) :
    (B * X).map (project π) = B * (X.map (project π)) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, Matrix.mul_apply, map_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact project_mul π (hB i k) (X k j)

/-- Inverse entries descend along the same retraction as the support
projection. A singular matrix has zero inverse by convention. -/
theorem gaussian_inverse {M : Matrix δ δ ℂ} (hM : M ∈ gaussianRat.matrix) :
    M⁻¹ ∈ gaussianRat.matrix := by
  by_cases hu : IsUnit M.det
  · obtain ⟨π, hπ⟩ := rational_retraction
    have he : M * M⁻¹.map (project π) = 1 := by
      rw [← project_product π hM, Matrix.mul_nonsing_inv M hu]
      exact Matrix.ext fun i j => project_fixed π hπ (gaussianRat.matrix.one_mem i j)
    rw [Matrix.inv_eq_right_inv he]
    exact fun i j => ⟨_, _, rfl, rfl⟩
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hu]
    exact gaussianRat.matrix.zero_mem

/-- Rational descent for a matrix projector expressed through a commuting
inner inverse. No assumptions on a rational eigenbasis are needed. -/
theorem projector_rational {B Q R : Matrix δ δ ℂ} (hB : B ∈ gaussianRat.matrix)
    (hBQ : B * Q = B) (hQB : Q * B = B) (hBR : B * R = Q) (hRB : R * B = Q) :
    Q ∈ gaussianRat.matrix := by
  obtain ⟨π, hπ⟩ := rational_retraction
  have hfix : B.map (project π) = B := Matrix.ext fun i j => project_fixed π hπ (hB i j)
  have h₁ : B * (Q.map (project π)) = B := by
    rw [← project_product π (B := B) hB, hBQ, hfix]
  have h₂ : B * (R.map (project π)) = Q.map (project π) := by
    rw [← project_product π (B := B) hB, hBR]
  have hQ : Q.map (project π) = Q := by
    calc
      _ = Q * (B * R.map (project π)) := by rw [← mul_assoc, hQB, h₂]
      _ = (R * B) * (Q.map (project π)) := by rw [hRB, h₂]
      _ = Q := by rw [mul_assoc, h₁, hRB]
  rw [← hQ]
  intro i j
  exact ⟨π (Q i j).re, π (Q i j).im, rfl, rfl⟩

theorem support_rational (V : unitary (Matrix δ δ ℂ)) (f : δ → ℝ)
    (hB : inBasis V f ∈ gaussianRat.matrix) :
    inBasis V (support f) ∈ gaussianRat.matrix := by
  have h : support f * f = f := by
    ext1 i
    by_cases hf : f i = 0
    · rw [Pi.mul_apply, hf, mul_zero]
    · rw [Pi.mul_apply, support_one hf, one_mul]
  refine projector_rational (R := inBasis V f⁻¹) hB ?_ ?_ ?_ ?_
  · rw [← inBasis_mul, mul_comm f, h]
  · rw [← inBasis_mul, h]
  · rw [← inBasis_mul, support]
  · rw [← inBasis_mul, mul_comm f⁻¹, support]

end
end MatrixDiscrepancy.Binomial

import Applications.Discrepancy.Curvature.Theory.Select

/-!
# Uniform normalization of the velocity

Division by the largest absolute coordinate preserves the homogeneous
slack equations and scales both quadratic quantities by the same factor.
-/
namespace MatrixDiscrepancy
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]

private lemma unit_factor [Nonempty ι] (h u : ι → ℝ)
    (hn : ¬ ((∀ i, h i = 0) ∧ (∀ i, u i = 0))) :
    ∃ c : ℝ, 0 < c ∧ (∀ i, |c * h i| ≤ 1 ∧ |c * u i| ≤ 1) ∧
      (∃ i, |c * h i| = 1 ∨ |c * u i| = 1) := by
  let f (i : ι) := max |h i| |u i|
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hle (i : ι) : |h i| ≤ f j ∧ |u i| ≤ f j :=
    max_le_iff.mp (hj i (Finset.mem_univ _))
  have hpos : 0 < f j := by
    by_contra! hz
    exact hn ⟨fun i => abs_nonpos_iff.mp ((hle i).1.trans hz),
      fun i => abs_nonpos_iff.mp ((hle i).2.trans hz)⟩
  have hp := inv_pos.mpr hpos
  have h1 : (f j)⁻¹ * f j = 1 := inv_mul_cancel₀ hpos.ne'
  have aux (x : ℝ) (hx : |x| ≤ f j) : |(f j)⁻¹ * x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hx hp.le).trans_eq h1
  refine ⟨_, hp, fun i => ⟨aux _ (hle i).1, aux _ (hle i).2⟩, j, ?_⟩
  rw [abs_mul, abs_mul, abs_of_pos hp]
  rcases le_total |u j| |h j| with hj' | hj'
  · left
    exact (congrArg ((f j)⁻¹ * ·) (max_eq_left hj').symm).trans h1
  · right
    exact (congrArg ((f j)⁻¹ * ·) (max_eq_right hj').symm).trans h1

/-- A feasible state's tangent space contains a low-cost direction with
infinity norm exactly one. -/
theorem select_unit_direction [DecidableEq ι] [Nonempty ι] {p : ℕ} {B : ι → Matrix δ δ ℂ}
    {A : ∀ i, SpectralCap (B i) p} {K M : Matrix δ δ ℂ} {x r : ι → ℝ}
    (hp : 2 ≤ p) (hf : Feas A K x r M) (X U : ι → Matrix δ δ ℂ)
    (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian)
    (hQX : ∀ i, (A i).Q * X i = X i) (hQU : ∀ i, (A i).Q * U i = U i)
    (heq : ∀ i, (p:ℝ) • X i ^ 2 ≤ U i)
    (hbound : ∀ i, U i ≤ (4 / ((p:ℝ) * r i ^ 2)) • (1 : Matrix δ δ ℂ)) :
    let C := fun i => compMat (A i)
    let g := fun i => gap (A i) (x i) (r i) M
    let L := totL p C M g
    ∃ h u : ι → ℝ,
      let V := ∑ i, (h i • X i + u i • U i)
      let D := ∑ i, (1 + L (U i)) * (r i * (h i)^2 + 4 * (u i)^2 / r i)
      (∀ i, 25 * momentL p (C i) M V = 2 * r i / (4 - x i ^ 2) * u i +
           2 * x i * r i ^ 2 / (4 - x i ^ 2) ^ 2 * h i) ∧
      (∀ i, |h i| ≤ 1 ∧ |u i| ≤ 1) ∧ (∃ i, |h i| = 1 ∨ |u i| = 1) ∧
      0 < D ∧ (p:ℝ) * L (V * M⁻¹ * V) ≤ D / 32 := by
  intro C g L
  obtain ⟨h, u, hj, hd, he⟩ := select_direction hp hf X U hX hU hQX hQU heq hbound
  let V := ∑ i, (h i • X i + u i • U i)
  let D := ∑ i, (1 + L (U i)) * (r i * (h i)^2 + 4 * (u i)^2 / r i)
  change 0 < D at hd
  change (p:ℝ) * L (V * M⁻¹ * V) ≤ D / 32 at he
  have hn : ¬ ((∀ i, h i = 0) ∧ (∀ i, u i = 0)) := by
    rintro ⟨h0, u0⟩
    simp [D, h0, u0] at hd
  obtain ⟨c, hc, hle, hat⟩ := unit_factor h u hn
  have hv : (∑ i, ((c * h i) • X i + (c * u i) • U i)) = c • V := by
    simp only [V, Finset.smul_sum, smul_add, smul_smul]
  have hw : (∑ i, (1 + L (U i)) * (r i * (c * h i)^2 + 4 * (c * u i)^2 / r i)) =
      c^2 * D := by
    unfold D
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨fun i => c * h i, fun i => c * u i, ?_, hle, hat, ?_, ?_⟩
  · intro i
    rw [hv, map_smul, smul_eq_mul, mul_left_comm (25:ℝ) c, hj i]
    ring
  · rw [hw]
    exact mul_pos (sq_pos_of_pos hc) hd
  · rw [hv, hw, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq,
      map_smul, smul_eq_mul, mul_left_comm, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left he (sq_nonneg c)

end MatrixDiscrepancy

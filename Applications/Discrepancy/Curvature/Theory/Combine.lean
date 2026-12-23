import Applications.Discrepancy.Curvature.Theory.Moment

/-!
# Aggregating the curvature of the moment terms

The barrier contains a global inverse trace and one compressed moment per
active coordinate. On the slack tangent space, the reciprocal terms give
nonnegative weights 25 / gᵢ². Using the same weights on the velocity cost
and the acceleration term gives a single positive functional.
-/

namespace MatrixDiscrepancy

open Matrix Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]

/-- The weighted linear functional at the base point. -/
noncomputable def totL (p : ℕ) (C : ι → Matrix δ δ ℂ) (M : Matrix δ δ ℂ)
    (g : ι → ℝ) : Matrix δ δ ℂ →ₗ[ℝ] ℝ :=
  momentL 1 1 M + ∑ i, (25 / (g i)^2) • momentL p (C i) M

theorem totL_apply (p : ℕ) (C : ι → Matrix δ δ ℂ) (M : Matrix δ δ ℂ)
    (g : ι → ℝ) (W : Matrix δ δ ℂ) :
    totL p C M g W =
      momentL 1 1 M W + ∑ i, (25 / (g i)^2) * momentL p (C i) M W := by
  simp only [totL, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]

theorem totL_nonneg {p : ℕ} {C : ι → Matrix δ δ ℂ} {M : Matrix δ δ ℂ}
    {g : ι → ℝ} {W : Matrix δ δ ℂ} (hM : M.PosDef) (hW : W.PosSemidef) :
    0 ≤ totL p C M g W := by
  rw [totL_apply]
  exact add_nonneg (momentL_nonneg hM hW) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (momentL_nonneg hM hW))

/-- A uniform coefficient 2p works for every moment of order k between
one and p. Only the velocity term uses this comparison. -/
private lemma common_coefficient (p k : ℕ) (hk : 1 ≤ k) (hkp : k ≤ p)
    (Q : Matrix δ δ ℂ) (M V : ℝ → Matrix δ δ ℂ) (W : Matrix δ δ ℂ)
    (hM : (M 0).PosDef) (hV : (V 0).IsHermitian)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt M (-V t) t) (hW : HasDerivAt V (-W) 0) :
    ∃ a : ℝ, HasDerivAt (deriv (fun t => moment k Q (M t))) a 0 ∧
      a ≤ 2 * (p : ℝ) * momentL k Q (M 0) (V 0 * (M 0)⁻¹ * V 0) -
        momentL k Q (M 0) W := by
  obtain ⟨a, ha, hle⟩ := (moment_deriv_bound k hk Q M V W hM hV h hW).2
  have hP : (V 0 * (M 0)⁻¹ * V 0).PosSemidef := by
    simpa only [hV.eq] using hM.inv.posSemidef.conjTranspose_mul_mul_same (V 0)
  have hkp' : (k : ℝ) + 1 ≤ 2 * (p : ℝ) := by exact_mod_cast (show k + 1 ≤ 2 * p by omega)
  exact ⟨a, ha, hle.trans (sub_le_sub (mul_le_mul_of_nonneg_right hkp' (momentL_nonneg hM hP)) le_rfl)⟩

omit [Fintype δ] [DecidableEq δ] in
/-- The acceleration controls the weighted sum of the mᵢ, with the
additional unweighted term supplied by the scales in the potential. -/
private lemma acceleration_identity (L : Matrix δ δ ℂ →ₗ[ℝ] ℝ)
    (U : ι → Matrix δ δ ℂ) (m : ι → ℝ) (W : Matrix δ δ ℂ)
    (hacc : W = ∑ i, (m i / 12) • U i) :
    L W + (∑ i, m i / 12) = (∑ i, (1 + L (U i)) * m i) / 12 := by
  rw [hacc, map_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- The tangent-space curvature estimate. The total contribution of the
inverse trace, the weighted local moment derivatives and the scale
accelerations admits a quantitative bound whenever the direction has sufficiently
small energy relative to its squared weighted length. -/
theorem combined_curvature_bound (p : ℕ) (hp : 2 ≤ p) (C : ι → Matrix δ δ ℂ)
    (M V : ℝ → Matrix δ δ ℂ) (W : Matrix δ δ ℂ) (hM : (M 0).PosDef)
    (hV : (V 0).IsHermitian) (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt M (-V t) t)
    (hW : HasDerivAt V (-W) 0) (U : ι → Matrix δ δ ℂ) (m g : ι → ℝ)
    (hacc : W = ∑ i, (m i / 12) • U i)
    (hE : p * totL p C (M 0) g (V 0 * (M 0)⁻¹ * V 0) ≤
      (∑ i, (1 + totL p C (M 0) g (U i)) * m i) / 32) :
    ∃ ddF : ℝ, ∃ ddf : ι → ℝ,
      HasDerivAt (deriv (fun t => moment 1 1 (M t))) ddF 0 ∧
      (∀ i, HasDerivAt (deriv (fun t => moment p (C i) (M t))) (ddf i) 0) ∧
      ddF + (∑ i, (25 * ddf i / (g i)^2 - m i / 12)) ≤
        -(∑ i, (1 + totL p C (M 0) g (U i)) * m i) / 48 := by
  obtain ⟨ddF, hF, hFle⟩ := common_coefficient p 1 le_rfl (by omega) 1 M V W hM hV h hW
  choose ddf hf hfle using fun i => common_coefficient p p (by omega) le_rfl
    (C i) M V W hM hV h hW
  refine ⟨ddF, ddf, hF, hf, ?_⟩
  let X := V 0 * (M 0)⁻¹ * V 0
  let L := totL p C (M 0) g
  have hsum : (∑ i, 25 * ddf i / (g i)^2) ≤
      2 * (p : ℝ) * (∑ i, (25 / (g i)^2) * momentL p (C i) (M 0) X) -
      ∑ i, (25 / (g i)^2) * momentL p (C i) (M 0) W := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := mul_le_mul_of_nonneg_left (hfle i)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 25) (sq_nonneg (g i)))
    unfold X
    convert hi using 1 <;> ring
  have hbound : ddF + (∑ i, 25 * ddf i / (g i)^2) ≤ 2 * (p : ℝ) * L X - L W := by
    unfold L X
    unfold X at hsum
    rw [totL_apply, totL_apply]
    linarith only [hFle, hsum]
  have hcost := acceleration_identity L U m W hacc
  rw [Finset.sum_sub_distrib]
  change (p : ℝ) * L X ≤ (∑ i, (1 + L (U i)) * m i) / 32 at hE
  change _ ≤ -(∑ i, (1 + L (U i)) * m i) / 48
  linarith only [hE, hbound, hcost]

/-- The tangent-space curvature estimate. The total contribution of the
inverse trace, the weighted local moment derivatives and the scale
accelerations is strictly negative whenever the direction has sufficiently
small energy relative to its squared weighted length. -/
theorem combined_curvature (p : ℕ) (hp : 2 ≤ p) (C : ι → Matrix δ δ ℂ)
    (M V : ℝ → Matrix δ δ ℂ) (W : Matrix δ δ ℂ) (hM : (M 0).PosDef)
    (hV : (V 0).IsHermitian) (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt M (-V t) t)
    (hW : HasDerivAt V (-W) 0) (U : ι → Matrix δ δ ℂ) (m g : ι → ℝ)
    (hacc : W = ∑ i, (m i / 12) • U i)
    (hD : 0 < ∑ i, (1 + totL p C (M 0) g (U i)) * m i)
    (hE : p * totL p C (M 0) g (V 0 * (M 0)⁻¹ * V 0) ≤
      (∑ i, (1 + totL p C (M 0) g (U i)) * m i) / 32) :
    ∃ ddF : ℝ, ∃ ddf : ι → ℝ,
      HasDerivAt (deriv (fun t => moment 1 1 (M t))) ddF 0 ∧
      (∀ i, HasDerivAt (deriv (fun t => moment p (C i) (M t))) (ddf i) 0) ∧
      ddF + (∑ i, (25 * ddf i / (g i)^2 - m i / 12)) < 0 := by
  obtain ⟨ddF, ddf, h0, hi, h⟩ :=
    combined_curvature_bound p hp C M V W hM hV h hW U m g hacc hE
  exact ⟨ddF, ddf, h0, hi, h.trans_lt (div_neg_of_neg_of_pos (neg_neg_of_pos hD) (by norm_num))⟩

end MatrixDiscrepancy

import Applications.Discrepancy.Analysis.Theory.Curves

/-!
# From perturbations of a feasible matrix margin to the scalar disk model

All square roots here are taken at the fixed real base point. We transport
the perturbed inverse by congruence and use the original sublevel bound
to estimate the radius in normalized coordinates.
-/

namespace MatrixDiscrepancy

open Matrix Metric Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
noncomputable section

variable {δ : Type} [Fintype δ] [DecidableEq δ]
variable {ι : Type} [Fintype ι] {b : ℝ} {p : ℕ}
variable {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {K M N R : Matrix δ δ ℂ} {x r : ι → ℝ}

private lemma global_bound (hf : Feas A K x r M) (hv : value A x r M ≤ b) :
    ‖M⁻¹‖ ≤ b := by
  have ht : moment 1 1 M ≤ b := by
    apply le_trans _ hv
    apply le_add_of_nonneg_right
    exact Finset.sum_nonneg fun i _ => add_nonneg (hf.pos i).le (inv_nonneg.mpr (hf.slack i).le)
  apply (norm_le_trace hf.pd.inv.posSemidef).trans
  simpa only [moment, conjTranspose_one, one_mul, mul_one, pow_one] using ht

private lemma local_bound (hb : 18 ≤ b) (hf : Feas A K x r M)
    (hv : value A x r M ≤ b) (i : ι) :
    moment p (compMat (A i)) M ≤ b^2 / 75 := by
  have hp : 0 < b := by linarith
  have hx : (x i)^2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hf.cube i) 2
  have hr := ((hf.boundary_bounds hp hv).2 i).1
  have hs : 25 * (1 + moment p (compMat (A i)) M) < (r i)^2 / (4 - (x i)^2) :=
    sub_pos.mp (hf.slack i)
  have hh : (r i)^2 / (4 - (x i)^2) ≤ b^2 / 3 :=
    div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (hf.pos i).le hr 2)
      (by norm_num) (by linarith)
  linarith only [hs, hh]

private lemma whiten_id (hM : M.PosDef) (hR : R.PosDef) (hRR : R * R = M⁻¹) :
    R * M * R = 1 := by
  have hu := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  have h : R * (R * M * R) = R * 1 := by
    rw [← mul_assoc, ← mul_assoc, hRR,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), one_mul, mul_one]
  rw [← Matrix.nonsing_inv_mul_cancel_left R (R * M * R) hu, h,
    Matrix.nonsing_inv_mul_cancel_left R _ hu]

private lemma whiten_inv (hM : M.PosDef) (hR : R.PosDef) (hRR : R * R = M⁻¹)
    (N : Matrix δ δ ℂ) :
    R * (1 + R * N * R)⁻¹ * R = (M + N)⁻¹ := by
  have he : 1 + R * N * R = R * (M + N) * R := by
    rw [mul_add, add_mul, whiten_id hM hR hRR]
  have hu := (Matrix.isUnit_iff_isUnit_det R).mp hR.isUnit
  rw [he, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_nonsing_inv_cancel_left R _ hu,
    Matrix.nonsing_inv_mul_cancel_right R _ hu]

private lemma whiten_compression (hM : M.PosDef) (hR : R.PosDef) (hRR : R * R = M⁻¹)
    (N C : Matrix δ δ ℂ) :
    (R * C)ᴴ * (1 + R * N * R)⁻¹ * (R * C) = Cᴴ * (M + N)⁻¹ * C := by
  rw [conjTranspose_mul, hR.isHermitian.eq, ← mul_assoc _ R C,
    mul_assoc Cᴴ R, mul_assoc Cᴴ _ R, whiten_inv hM hR hRR]

private lemma whiten_factor (hR : R.PosDef) (hRR : R * R = M⁻¹)
    (C : Matrix δ δ ℂ) :
    (R * C)ᴴ * (R * C) = Cᴴ * M⁻¹ * C := by
  rw [conjTranspose_mul, hR.isHermitian.eq, ← mul_assoc, mul_assoc Cᴴ R R, hRR]

private lemma whiten_bound (hb : 18 ≤ b) (hR : R.PosDef) (hRR : R * R = M⁻¹)
    (hinv : ‖M⁻¹‖ ≤ b) (hn : ‖N‖ ≤ b^2 * (1 / b^9)) :
    ‖R * N * R‖ ≤ 1 / b^6 := by
  have hp : 0 < b := by linarith
  have hr : ‖R‖ * ‖R‖ ≤ b := by
    rwa [← Matrix.l2_opNorm_conjTranspose_mul_self, hR.isHermitian.eq, hRR]
  calc
    _ ≤ ‖R‖ * ‖N‖ * ‖R‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖R‖ * ‖R‖ * ‖N‖ := by ring
    _ ≤ b * (b^2 * (1 / b^9)) := mul_le_mul hr hn (norm_nonneg _) hp.le
    _ = _ := by field_simp

private lemma small_radius (hb : 18 ≤ b) : 2 * (1 / b^9) < 1 := by
  have h9 := pow_le_pow_right₀ (show 1 ≤ b by linarith) (by decide : 1 ≤ 9)
  rw [pow_one] at h9
  have hp : 0 < b := by linarith
  field_simp
  linarith

noncomputable local instance bridgeStar : CStarAlgebra (Matrix δ δ ℂ) where

private lemma shifted_pos (hb : 18 ≤ b)
    (hM : M.PosDef) (hl : b⁻¹ • (1 : Matrix δ δ ℂ) ≤ M)
    (hN : (M + N).IsHermitian) (hn : ‖N‖ ≤ b^2 * (1 / b^9)) :
    (M + N).PosDef := by
  have hp : 0 < b := by linarith
  have h6 := pow_le_pow_right₀ (show 1 ≤ b by linarith) (by decide : 1 ≤ 6)
  rw [pow_one] at h6
  have hs : ‖M - (M + N)‖ ≤ b⁻¹ / 2 := by
    rw [sub_add_cancel_left, norm_neg]
    apply hn.trans
    field_simp
    linarith
  have hd : IsSelfAdjoint (M - (M + N)) := hM.isHermitian.sub hN
  have hu := hd.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hu
  have hbound : M - (M + N) ≤ (b⁻¹ / 2) • (1 : Matrix δ δ ℂ) :=
    hu.trans (smul_le_smul_of_nonneg_right hs zero_le_one)
  have hhalf : (b⁻¹ / 2) • (1 : Matrix δ δ ℂ) ≤ M + N := by
    apply le_of_add_le_add_left (a := (b⁻¹ / 2) • (1 : Matrix δ δ ℂ))
    rw [← add_smul, add_halves]
    exact hl.trans (sub_le_iff_le_add.mp hbound)
  have hpos := (PosDef.one (n := δ) (R := ℂ)).smul (by positivity : 0 < b⁻¹ / 2)
  simpa using hpos.add_posSemidef (Matrix.le_iff.mp hhalf)

private lemma moment_complex (hM : M.PosDef) (p : ℕ) (C : Matrix δ δ ℂ) :
    (moment p C M : ℂ) = ((Cᴴ * M⁻¹ * C) ^ p).trace := by
  have hz := ((hM.inv.posSemidef.conjTranspose_mul_mul_same C).pow p).trace_nonneg
  exact Complex.ext rfl (Complex.nonneg_iff.mp hz).2

private lemma gap_complex (hM : M.PosDef) {A' : Matrix δ δ ℂ} (a : SpectralCap A' p)
    (x r : ℂ) (hx : (x.re : ℂ) = x) (hr : (r.re : ℂ) = r) :
    (gap a x.re r.re M : ℂ) =
      r ^ 2 / (4 - x ^ 2) - 25 * (1 + (((compMat a)ᴴ * M⁻¹ * compMat a) ^ p).trace) := by
  unfold gap
  push_cast
  rw [hr, hx, moment_complex hM]

variable {y s : ι → ℂ → ℂ} {D : ℂ → Matrix δ δ ℂ}

private lemma real_mem {t : ℝ} (ht : |t| ≤ 1 / b^9) :
    (t : ℂ) ∈ closedBall (0 : ℂ) (1 / b^9) := by
  rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs]

private lemma scale_pos (hf : Feas A K x r M) (hb : 18 ≤ b)
    (hs : MatrixDiscrepancy.Small b x r M y s D) (t : ℝ) (ht : |t| ≤ 1 / b^9) (i : ι) :
    0 < (s i t).re := by
  have h := (Complex.abs_re_le_norm _).trans (hs.ds i _ (real_mem ht))
  rw [Complex.sub_re, hs.s0, Complex.ofReal_re] at h
  linarith only [(abs_le.mp h).1, hf.scale_lower i, small_radius hb]

omit [Fintype ι] in
private lemma diskGap_real (hM : M.PosDef) (hR : R.PosDef) (hRR : R * R = M⁻¹)
    (hs : MatrixDiscrepancy.Small b x r M y s D)
    (t : ℝ) (hN : (M + D t).PosDef) (i : ι) :
    diskGap p (R * compMat (A i)) (fun z => R * D z * R) (y i) (s i) t =
      (gap (A i) (y i t).re (s i t).re (M + D t) : ℂ) := by
  rw [diskGap, whiten_compression hM hR hRR, gap_complex hN _ _ _ (hs.realy i t) (hs.reals i t)]

omit [Fintype ι] in
private lemma diskGap_base (hM : M.PosDef) (hR : R.PosDef) (hRR : R * R = M⁻¹)
    (hs : MatrixDiscrepancy.Small b x r M y s D) (i : ι) :
    diskGap p (R * compMat (A i)) (fun z => R * D z * R) (y i) (s i) 0 =
      (gap (A i) (x i) (r i) M : ℂ) := by
  have h0 : (M + D ((0 : ℝ) : ℂ)).PosDef := by simpa only [Complex.ofReal_zero,
    hs.D0, add_zero] using hM
  simpa only [Complex.ofReal_zero, hs.D0, hs.y0, hs.s0, Complex.ofReal_re, add_zero] using
    diskGap_real (A := A) hM hR hRR hs 0 h0 i

private lemma real_value (hM : M.PosDef) (hR : R.PosDef) (hRR : R * R = M⁻¹)
    (hs : MatrixDiscrepancy.Small b x r M y s D) (t : ℝ) (hN : (M + D t).PosDef) :
    realPath (diskPotential p R (fun i => R * compMat (A i))
      (fun z => R * D z * R) y s) t =
    value A (fun i => (y i t).re) (fun i => (s i t).re) (M + D t) := by
  unfold realPath diskPotential value
  rw [Complex.add_re, Complex.re_sum, hR.isHermitian.eq, whiten_inv hM hR hRR]
  have hm : moment 1 1 (M + D t) = ((M + D t)⁻¹).trace.re := by simp [moment]
  rw [hm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.add_re, diskGap_real hM hR hRR hs t hN i, ← Complex.ofReal_inv, Complex.ofReal_re]

private lemma real_slack_of_bound {g g' : ℝ} (hb : 0 < b) (hg : b⁻¹ ≤ g)
    (h : ‖(g' : ℂ) - (g : ℂ)‖ < 1 / (2 * b)) : 0 < g' := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  rw [show 1 / (2 * b) = b⁻¹ / 2 by rw [← one_div]; ring] at h
  linarith only [(abs_lt.mp h).1, hg, inv_pos.mpr hb]

/-- A feasible state of bounded potential supplies all initial conditions
for the analytic disk argument. The small-perturbation hypotheses involve
only the raw coordinates and margin, without any inverse or denominator.
The complex scalar model agrees with the actual potential at every real
parameter in the disk. The sign cube and affine budget remain separate. -/
theorem controlled_of_small (hf : Feas A K x r M) (hv : value A x r M ≤ b)
    (hb : 18 ≤ b) (hd : (Fintype.card δ : ℝ) ≤ b) (hp : 2 ≤ p) (hpb : (p : ℝ) ≤ b)
    (hs : MatrixDiscrepancy.Small b x r M y s D) :
    ∃ f, Controlled A b M y s D f := by
  have hpos : 0 < b := by linarith
  have hk : 1 ≤ p := by omega
  let R := CFC.sqrt M⁻¹
  let W := fun i => R * compMat (A i)
  let T := fun z => R * D z * R
  have hR : R.PosDef := hf.pd.inv.isStrictlyPositive.sqrt.posDef
  have hRR : R * R = M⁻¹ := CFC.sqrt_mul_sqrt_self _ hf.pd.inv.posSemidef.nonneg
  have h0 : T 0 = 0 := by simp only [T, hs.D0, mul_zero, zero_mul]
  have ht (z : ℂ) (hz : z ∈ closedBall 0 (1 / b^9)) : ‖T z‖ ≤ 1 / b^6 :=
    whiten_bound hb hR hRR (global_bound hf hv) (hs.dD z hz)
  have hT : DifferentiableOn ℂ T (closedBall 0 (1 / b^9)) :=
    (hs.holD.const_mul R).mul_const R
  have hx (i : ι) : ‖y i 0‖ ≤ 1 := by
    rw [hs.y0, Complex.norm_real, Real.norm_eq_abs]; exact hf.cube i
  have hr (i : ι) : 1 ≤ ‖s i 0‖ ∧ ‖s i 0‖ ≤ b := by
    rw [hs.s0, Complex.norm_of_nonneg (hf.pos i).le]
    exact ⟨hf.scale_lower i, ((hf.boundary_bounds hpos hv).2 i).1⟩
  have hm (i : ι) : (((W i)ᴴ * W i) ^ p).trace.re ≤ b^2 / 75 := by
    unfold W
    rw [whiten_factor hR hRR]
    exact local_bound hb hf hv i
  have hg0 (i : ι) : diskGap p (W i) T (y i) (s i) 0 = (gap (A i) (x i) (r i) M : ℂ) :=
    diskGap_base hf.pd hR hRR hs i
  have hg (i : ι) : 1 / b ≤ ‖diskGap p (W i) T (y i) (s i) 0‖ := by
    rw [hg0, Complex.norm_of_nonneg (hf.slack i).le, one_div]
    exact ((hf.boundary_bounds hpos hv).2 i).2
  have hinit : (Rᴴ * R).trace.re +
      (∑ i, (‖s i 0‖ + ‖(diskGap p (W i) T (y i) (s i) 0)⁻¹‖)) ≤ b := by
    have ht0 : (Rᴴ * R).trace.re = moment 1 1 M := by
      rw [hR.isHermitian.eq, hRR]
      simp only [moment, conjTranspose_one, one_mul, mul_one, pow_one]
    rw [ht0]
    apply le_trans _ hv
    unfold value
    apply add_le_add_right
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hs.s0, Complex.norm_of_nonneg (hf.pos i).le, hg0, norm_inv,
      Complex.norm_of_nonneg (hf.slack i).le]
  have hpd (t : ℝ) (ht' : |t| ≤ 1 / b^9) : (M + D t).PosDef :=
    shifted_pos hb hf.pd (hf.boundary_bounds hpos hv).1 (hs.herm t) (hs.dD _ (real_mem ht'))
  refine ⟨diskPotential p R W T y s,
    disk_model_of_perturbations hb hd hk hpb R W T y s hT hs.holy hs.hols h0 hx hr hm hg
      ht hs.dy hs.ds hinit, hpd, scale_pos hf hb hs, ?_, ?_⟩
  · intro t ht' i
    have htmem := real_mem ht'
    have hs' : ‖diskGap p (W i) T (y i) (s i) t - diskGap p (W i) T (y i) (s i) 0‖ <
        1 / (2 * b) := by
      simp only [diskGap, h0, add_zero, inv_one, mul_one]
      exact single_slack_change hb hd hk hpb (W i) (ht _ htmem) (hm i)
        (reserve_change hb (hx i) (hr i).2 (hs.dy i _ htmem) (hs.ds i _ htmem)).2
    have he : diskGap p (W i) T (y i) (s i) t =
        (gap (A i) (y i t).re (s i t).re (M + D t) : ℂ) :=
      diskGap_real hf.pd hR hRR hs t (hpd t ht') i
    rw [he, hg0] at hs'
    exact real_slack_of_bound hpos ((hf.boundary_bounds hpos hv).2 i).2 hs'
  · intro t ht'
    exact real_value hf.pd hR hRR hs t (hpd t ht')

end
end MatrixDiscrepancy

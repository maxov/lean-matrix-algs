import Applications.Discrepancy.Curvature.Theory.Power
import Applications.Discrepancy.Analysis.Theory.Cauchy

/-!
# Analytic continuation of a normalized trial model

The smooth branches stay fixed along the disk. The functions x, r, and T
are the trial coordinates, scales, and normalized change of margin. The
constant matrices W contain the unperturbed square root and compressions.
-/

namespace MatrixDiscrepancy
open Matrix Metric
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {δ : Type} [Fintype δ] [DecidableEq δ]
variable {ι : Type} [Fintype ι] {B : ℝ}

noncomputable def diskGap (k : ℕ) (W : Matrix δ δ ℂ)
    (T : ℂ → Matrix δ δ ℂ) (x r : ℂ → ℂ) (z : ℂ) : ℂ :=
  r z ^ 2 / (4 - x z ^ 2) - 25 * (1 + ((Wᴴ * (1 + T z)⁻¹ * W) ^ k).trace)

/-- The scalar potential on one orientation of the trial curve. -/
noncomputable def diskPotential (k : ℕ) (W₀ : Matrix δ δ ℂ)
    (W : ι → Matrix δ δ ℂ) (T : ℂ → Matrix δ δ ℂ) (x r : ι → ℂ → ℂ) (z : ℂ) : ℂ :=
  (W₀ᴴ * (1 + T z)⁻¹ * W₀).trace +
    ∑ i, (r i z + (diskGap k (W i) T (x i) (r i) z)⁻¹)

/-- The trace of the global inverse varies by at most the original trace.
This uses the same compression estimate as each local term, with k = 1. -/
theorem disk_global_bound (hB : 18 ≤ B) (hd : (Fintype.card δ : ℝ) ≤ B)
    (W : Matrix δ δ ℂ) {T : Matrix δ δ ℂ} (ht : ‖T‖ ≤ 1 / B ^ 6) :
    ‖(Wᴴ * (1 + T)⁻¹ * W).trace‖ ≤ 2 * (Wᴴ * W).trace.re := by
  have hp : 0 < B := by linarith
  have hpow : 4 * B ≤ B ^ 6 := by
    have h5 := pow_le_pow_right₀ (show 1 ≤ B by linarith) (by decide : 1 ≤ 5)
    rw [pow_one] at h5
    rw [pow_succ]
    nlinarith
  have hsmall : 4 * ((1:ℕ):ℝ) * (1 / B ^ 6) ≤ 1 := by
    rw [Nat.cast_one]
    field_simp
    linarith
  have hb := compressed_moment_change W ht le_rfl hsmall
  rw [pow_one, pow_one, Nat.cast_one, mul_one] at hb
  have hdim : (Fintype.card δ : ℝ) * (4 * (1 / B ^ 6)) ≤ 1 := by
    field_simp
    linarith
  have hz := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self W).trace_nonneg
  have hle := hb.trans (mul_le_of_le_one_left hz.1 hdim)
  have htr : ‖(Wᴴ * W).trace‖ = (Wᴴ * W).trace.re := by
    have eq : ((Wᴴ * W).trace.re : ℂ) = (Wᴴ * W).trace :=
      Complex.ext rfl hz.2
    exact (congrArg norm eq.symm).trans (Complex.norm_of_nonneg hz.1)
  exact (norm_le_norm_sub_add _ (Wᴴ * W).trace).trans (by rw [htr, two_mul]; gcongr)

/-- A small holomorphic perturbation of the identity has holomorphic inverse
throughout the closed disk. -/
theorem disk_holomorphic_inverse (hB : 18 ≤ B) {T : ℂ → Matrix δ δ ℂ}
    (hT : DifferentiableOn ℂ T (closedBall 0 (1 / B ^ 9)))
    (ht : ∀ z ∈ closedBall 0 (1 / B ^ 9), ‖T z‖ ≤ 1 / B ^ 6) :
    DifferentiableOn ℂ (fun z => (1 + T z)⁻¹) (closedBall 0 (1 / B ^ 9)) := by
  have h1 : 1 / B ^ 6 < 1 := by
    have h6 := pow_le_pow_right₀ (show 1 ≤ B by linarith) (by decide : 1 ≤ 6)
    rw [pow_one] at h6
    have hp : 0 < B := by linarith
    field_simp
    linarith
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  intro z hz
  have hu : IsUnit (1 + T z) := by
    have hne : ‖-T z‖ < 1 := by rw [norm_neg]; exact (ht z hz).trans_lt h1
    simpa only [Units.val_oneSub, sub_neg_eq_add] using (Units.oneSub (-T z) hne).isUnit
  exact (differentiableAt_inverse (𝕜 := ℂ) hu).comp_differentiableWithinAt z
    ((hT.const_add 1) z hz)

/-- On the audit disk the fixed-branch model is holomorphic and has norm
at most 2B. Only the inputs T, x and r are assumed holomorphic. Both the
matrix inverse and the reciprocal slacks are handled in the proof. -/
theorem disk_model_of_perturbations (hB : 18 ≤ B) (hd : (Fintype.card δ : ℝ) ≤ B)
    {k : ℕ} (hk : 1 ≤ k) (hkB : (k : ℝ) ≤ B)
    (W₀ : Matrix δ δ ℂ) (W : ι → Matrix δ δ ℂ)
    (T : ℂ → Matrix δ δ ℂ) (x r : ι → ℂ → ℂ)
    (hT : DifferentiableOn ℂ T (closedBall 0 (1 / B ^ 9)))
    (hx : ∀ i, DifferentiableOn ℂ (x i) (closedBall 0 (1 / B ^ 9)))
    (hr : ∀ i, DifferentiableOn ℂ (r i) (closedBall 0 (1 / B ^ 9)))
    (hT0 : T 0 = 0) (hx0 : ∀ i, ‖x i 0‖ ≤ 1)
    (hr0 : ∀ i, 1 ≤ ‖r i 0‖ ∧ ‖r i 0‖ ≤ B)
    (hf : ∀ i, (((W i)ᴴ * W i) ^ k).trace.re ≤ B ^ 2 / 75)
    (hg : ∀ i, 1 / B ≤ ‖diskGap k (W i) T (x i) (r i) 0‖)
    (ht : ∀ z ∈ closedBall 0 (1 / B ^ 9), ‖T z‖ ≤ 1 / B ^ 6)
    (hdx : ∀ i, ∀ z ∈ closedBall 0 (1 / B ^ 9), ‖x i z - x i 0‖ ≤ 2 * (1 / B ^ 9))
    (hdr : ∀ i, ∀ z ∈ closedBall 0 (1 / B ^ 9), ‖r i z - r i 0‖ ≤ 2 * (1 / B ^ 9))
    (hinit : (W₀ᴴ * W₀).trace.re +
      ∑ i, (‖r i 0‖ + ‖(diskGap k (W i) T (x i) (r i) 0)⁻¹‖) ≤ B) :
    DiskModel B (diskPotential k W₀ W T x r) := by
  let S := closedBall (0 : ℂ) (1 / B ^ 9)
  let g := fun i => diskGap k (W i) T (x i) (r i)
  have hslack (i : ι) (z : ℂ) (hz : z ∈ S) :
      g i z ≠ 0 ∧ ‖(g i z)⁻¹‖ ≤ 2 * ‖(g i 0)⁻¹‖ := by
    have hb := hg i
    simp only [diskGap, hT0, add_zero, inv_one, mul_one] at hb
    simpa only [g, diskGap, hT0, add_zero, inv_one, mul_one] using
      reciprocal_slack_bound hB hd hk hkB (W i) (ht z hz) (hf i)
        (hx0 i) (hr0 i).2 (hdx i z hz) (hdr i z hz) hb
  constructor
  · have hi := disk_holomorphic_inverse hB hT ht
    let tr := (traceLinearMap δ ℂ ℂ).toContinuousLinearMap
    have hglobal : DifferentiableOn ℂ (fun z => (W₀ᴴ * (1 + T z)⁻¹ * W₀).trace) S :=
      tr.differentiable.comp_differentiableOn ((hi.const_mul W₀ᴴ).mul_const W₀)
    have hterm (i : ι) : DifferentiableOn ℂ (fun z => r i z + (g i z)⁻¹) S := by
      have hmoment :
          DifferentiableOn ℂ (fun z => (((W i)ᴴ * (1 + T z)⁻¹ * W i) ^ k).trace) S :=
        tr.differentiable.comp_differentiableOn
          (((hi.const_mul (W i)ᴴ).mul_const (W i)).fun_pow k)
      have hne (z : ℂ) (hz : z ∈ S) : 4 - x i z ^ 2 ≠ 0 :=
        norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2)
          (reserve_change hB (hx0 i) (hr0 i).2 (hdx i z hz) (hdr i z hz)).1)
      have hreserve : DifferentiableOn ℂ (fun z => r i z ^ 2 / (4 - x i z ^ 2)) S :=
        ((hr i).fun_pow 2).div (((hx i).fun_pow 2).const_sub 4) hne
      have hgap : DifferentiableOn ℂ (g i) S :=
        hreserve.sub ((hmoment.const_add 1).const_mul 25)
      exact (hr i).add (hgap.inv fun z hz => (hslack i z hz).1)
    have hsum : DifferentiableOn ℂ (fun z => ∑ i, (r i z + (g i z)⁻¹)) S :=
      DifferentiableOn.fun_sum (fun i _ => hterm i)
    exact hglobal.add hsum
  · intro z hz
    have hz' : z ∈ S := sphere_subset_closedBall hz
    have hsmall : 2 * (1 / B ^ 9) ≤ 1 := by
      have h9 := pow_le_pow_right₀ (show 1 ≤ B by linarith) (by decide : 1 ≤ 9)
      rw [pow_one] at h9
      have hp : 0 < B := by linarith
      field_simp
      linarith
    have hri (i : ι) : ‖r i z‖ ≤ 2 * ‖r i 0‖ := by
      linarith only [norm_le_norm_sub_add (r i z) (r i 0), hdr i z hz', hsmall, (hr0 i).1]
    have hterm (i : ι) : ‖r i z + (g i z)⁻¹‖ ≤ 2 * (‖r i 0‖ + ‖(g i 0)⁻¹‖) := by
      rw [mul_add]
      exact (norm_add_le _ _).trans (add_le_add (hri i) (hslack i z hz').2)
    have hsum : ‖∑ i, (r i z + (g i z)⁻¹)‖ ≤ 2 * ∑ i, (‖r i 0‖ + ‖(g i 0)⁻¹‖) := by
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
    unfold diskPotential
    refine (norm_add_le _ _).trans ((add_le_add (disk_global_bound hB hd W₀ (ht z hz')) hsum).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hinit (by norm_num)

end MatrixDiscrepancy

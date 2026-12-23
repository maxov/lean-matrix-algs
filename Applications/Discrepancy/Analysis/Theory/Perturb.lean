import Applications.Discrepancy.Analysis.Theory.Curves
import Applications.Discrepancy.Analysis.Theory.Quantitative

/-!
# Uniform control of trial perturbations

For unit velocities the quadratic and cubic terms are small on
the same complex disk. The fixed affine slopes transmit these bounds
to the margin. No assumption on the continuity of rounding is needed.
-/

namespace MatrixDiscrepancy
open Matrix Metric
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ] {b : ℝ}

def cy (x h ex : ι → ℝ) (i : ι) (z : ℂ) : ℂ :=
  ↑(x i) + z * ↑(h i) + z^3 * ↑(ex i)

def cs (r h u er : ι → ℝ) (i : ι) (z : ℂ) : ℂ :=
  ↑(r i) + z * ↑(u i) - z^2 / 24 * ↑(trialMass (r i) (h i) (u i)) + z^3 * ↑(er i)

def cD (X U : ι → Matrix δ δ ℂ) (x r h u ex er : ι → ℝ) (z : ℂ) : Matrix δ δ ℂ :=
  -∑ i, ((cy x h ex i z - ↑(x i)) • X i + (cs r h u er i z - ↑(r i)) • U i)

def cE (X U : ι → Matrix δ δ ℂ) (ex er : ι → ℝ) : Matrix δ δ ℂ :=
  -∑ i, (ex i • X i + er i • U i)

theorem trialMass_coeff_bound {r h u : ℝ} (hb : 18 ≤ b)
    (hr : 1 ≤ r) (hrb : r ≤ b) (hh : |h| ≤ 1) (hu : |u| ≤ 1) :
    |trialMass r h u / 24| ≤ b := by
  have rp : 0 < r := by linarith
  have h2 : h^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg h) hh 2
  have u2 : u^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg u) hu 2
  unfold trialMass
  rw [abs_of_nonneg (by positivity)]
  have he : 4 * u ^ 2 / r ≤ 4 := (div_le_self (by positivity) hr).trans (by linarith)
  linarith only [mul_le_of_le_one_right rp.le h2, hrb, he, hb]

private theorem displacement {z a c e : ℂ} (hb : 18 ≤ b)
    (hz : z ∈ closedBall (0 : ℂ) (1 / b^9)) (ha : ‖a‖ ≤ 1)
    (hc : ‖c‖ ≤ b) (he : ‖e‖ ≤ 1) :
    ‖z * a + z^2 * c + z^3 * e‖ ≤ 2 * (1 / b^9) := by
  have hp : 0 < b := by linarith
  have hz' : ‖z‖ ≤ 1 / b^9 := by simpa only [mem_closedBall, dist_zero_right] using hz
  have h8 := pow_le_pow_right₀ (show 1 ≤ b by linarith) (by decide : 1 ≤ 8)
  rw [pow_one] at h8
  have hsmall : ‖z‖ * b ≤ 1 / 2 := by
    apply (mul_le_mul_of_nonneg_right hz' hp.le).trans
    field_simp
    linarith
  have hz2 : ‖z‖ ≤ 1 / 2 := by
    exact (le_mul_of_one_le_right (norm_nonneg z) (by linarith : 1 ≤ b)).trans hsmall
  calc
    _ ≤ (‖z‖ * ‖a‖ + ‖z‖^2 * ‖c‖) + ‖z‖^3 * ‖e‖ := by
      have hm : ‖z * a + z^2 * c + z^3 * e‖ ≤ ‖z*a‖ + ‖z^2*c‖ + ‖z^3*e‖ :=
          (norm_add_le (z * a + z^2 * c) (z^3 * e)).trans
            (add_le_add (norm_add_le (z*a) (z^2*c)) le_rfl)
      rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow] at hm
      exact hm
    _ ≤ (‖z‖ * 1 + ‖z‖^2 * b) + ‖z‖^3 * 1 := by gcongr
    _ ≤ 2 * ‖z‖ := by
      have hzs : ‖z‖^2 ≤ 1 / 2 := le_trans (pow_le_pow_left₀ (norm_nonneg _) hz2 2) (by norm_num)
      linarith only [mul_le_mul_of_nonneg_left hsmall (norm_nonneg z),
        mul_le_mul_of_nonneg_left hzs (norm_nonneg z)]
    _ ≤ _ := by gcongr

omit [Fintype ι] in
theorem cy_real (x h ex : ι → ℝ) (i : ι) (t : ℝ) :
    cy x h ex i t = ↑(x i + t * h i + t^3 * ex i) := by
  simp [cy]

omit [Fintype ι] in
theorem cs_real (r h u er : ι → ℝ) (i : ι) (t : ℝ) :
    cs r h u er i t = ↑(trialScale (r i) (h i) (u i) t + t^3 * er i) := by
  simp [cs, trialScale]

omit [Fintype δ] [DecidableEq δ] in
theorem cE_herm (X U : ι → Matrix δ δ ℂ) (ex er : ι → ℝ)
    (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian) :
    (cE X U ex er).IsHermitian := by
  unfold cE IsHermitian
  rw [conjTranspose_neg, conjTranspose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial, star_trivial,
    (hX i).eq, (hU i).eq]

omit [Fintype δ] [DecidableEq δ] in
theorem cD_real (M : Matrix δ δ ℂ) (X U : ι → Matrix δ δ ℂ)
    (x r h u ex er : ι → ℝ) (t : ℝ) :
    M + cD X U x r h u ex er t = trialM M X U r h u t + (t^3) • cE X U ex er := by
  have step (i : ι) :
      (cy x h ex i t - ↑(x i)) • X i + (cs r h u er i t - ↑(r i)) • U i =
      t • (h i • X i + u i • U i) - (t^2 / 2) • (trialMass (r i) (h i) (u i) / 12) • U i +
        (t^3) • (ex i • X i + er i • U i) := by
    have hx : x i + t * h i + t^3 * ex i - x i = t * h i + t^3 * ex i := by ring
    have hs : trialScale (r i) (h i) (u i) t + t^3 * er i - r i =
        t * u i - (t^2 / 2) * (trialMass (r i) (h i) (u i) / 12) + t^3 * er i := by
      unfold trialScale
      ring
    rw [cy_real, cs_real, ← Complex.ofReal_sub, ← Complex.ofReal_sub, hx, hs,
      Complex.coe_smul, Complex.coe_smul]
    simp only [add_smul, sub_smul, smul_add, smul_smul]
    abel
  unfold cD trialM trialW cE
  simp only [step, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum,
    smul_neg, smul_add]
  abel

theorem cubic_small (M : Matrix δ δ ℂ) (X U : ι → Matrix δ δ ℂ)
    (x r h u ex er : ι → ℝ) (hb : 18 ≤ b) (hn : 4 * (Fintype.card ι : ℝ) ≤ b)
    (hM : M.IsHermitian) (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian)
    (hx : ∀ i, ‖X i‖ ≤ 1) (hu : ∀ i, ‖U i‖ ≤ 1)
    (hr : ∀ i, 1 ≤ r i ∧ r i ≤ b) (hv : ∀ i, |h i| ≤ 1 ∧ |u i| ≤ 1)
    (he : ∀ i, |ex i| ≤ 1 / 2 ∧ |er i| ≤ 1 / 2) :
    Small b x r M (cy x h ex) (cs r h u er) (cD X U x r h u ex er) := by
  have hp : 0 < b := by linarith
  have dy (i : ι) (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (1 / b^9)) :
      ‖cy x h ex i z - ↑(x i)‖ ≤ 2 * (1 / b^9) := by
    have hv' : ‖(h i : ℂ)‖ ≤ 1 := by simpa using (hv i).1
    have he' : ‖(ex i : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith [(he i).1]
    have hh := displacement hb hz hv' (show ‖(0 : ℂ)‖ ≤ b by simpa using hp.le) he'
    rw [show cy x h ex i z - ↑(x i) = z * ↑(h i) + z^2 * 0 + z^3 * ↑(ex i) by unfold cy; ring]
    exact hh
  have ds (i : ι) (z : ℂ) (hz : z ∈ closedBall (0:ℂ) (1 / b^9)) :
      ‖cs r h u er i z - ↑(r i)‖ ≤ 2 * (1 / b^9) := by
    have hv' : ‖(u i : ℂ)‖ ≤ 1 := by simpa using (hv i).2
    have he' : ‖(er i : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; linarith [(he i).2]
    let c : ℂ := -↑(trialMass (r i) (h i) (u i) / 24)
    have hc : ‖c‖ ≤ b := by
      unfold c
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact trialMass_coeff_bound hb (hr i).1 (hr i).2 (hv i).1 (hv i).2
    rw [show cs r h u er i z - ↑(r i) = z * ↑(u i) + z^2 * c + z^3 * ↑(er i) by
      unfold cs c; push_cast; ring]
    exact displacement hb hz hv' hc he'
  have hcy (i : ι) : cy x h ex i 0 = (x i : ℂ) := by simp [cy]
  have hcs (i : ι) : cs r h u er i 0 = (r i : ℂ) := by simp [cs]
  have hy (i : ι) : DifferentiableOn ℂ (cy x h ex i) (closedBall 0 (1 / b^9)) := by
    unfold cy
    fun_prop
  have hs (i : ι) : DifferentiableOn ℂ (cs r h u er i) (closedBall 0 (1 / b^9)) := by
    unfold cs
    fun_prop
  refine ⟨?_, hy, hs, ?_, hcy, hcs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold cD
    apply DifferentiableOn.neg
    exact DifferentiableOn.fun_sum fun i _ =>
      (((hy i).sub_const _).smul_const _).add (((hs i).sub_const _).smul_const _)
  · simp [cD, hcy, hcs]
  · intro z hz
    have hc (i : ι) :
        ‖(cy x h ex i z - ↑(x i)) • X i + (cs r h u er i z - ↑(r i)) • U i‖ ≤ 4 * (1 / b^9) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      linarith only [(mul_le_of_le_one_right (norm_nonneg _) (hx i)).trans (dy i z hz),
        (mul_le_of_le_one_right (norm_nonneg _) (hu i)).trans (ds i z hz)]
    unfold cD
    rw [norm_neg]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hc i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_comm _ (4:ℝ)]
    exact mul_le_mul_of_nonneg_right (hn.trans (by nlinarith)) (by positivity)
  · intro i z hz
    rw [hcy]
    exact dy i z hz
  · intro i z hz
    rw [hcs]
    exact ds i z hz
  · intro i t
    rw [cy_real, Complex.ofReal_re]
  · intro i t
    rw [cs_real, Complex.ofReal_re]
  · intro t
    rw [cD_real]
    apply (trialM_herm M X U r h u hM hX hU t).add
    rw [IsHermitian, conjTranspose_smul, star_trivial, (cE_herm X U ex er hX hU).eq]

omit [Fintype ι] in
theorem freeze_small (M : Matrix δ δ ℂ) (x r : ι → ℝ) (hb : 18 ≤ b)
    (hM : M.IsHermitian) :
    Small b x r M (fun i _ => (x i : ℂ)) (fun i _ => (r i : ℂ))
      (fun z => (-z) • (1 : Matrix δ δ ℂ)) := by
  have hp : 0 < b := by linarith
  refine ⟨by fun_prop, fun i => by fun_prop, fun i => by fun_prop, by simp, fun _ => rfl,
    fun _ => rfl, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  · intro z hz
    have hz' : ‖z‖ ≤ 1 / b^9 := by simpa only [mem_closedBall, dist_zero_right] using hz
    rw [norm_smul, norm_neg]
    have h1 : ‖(1 : Matrix δ δ ℂ)‖ ≤ 1 := by
      rcases isEmpty_or_nonempty δ with h | h
      · rw [Subsingleton.elim (1 : Matrix δ δ ℂ) 0, norm_zero]
        exact zero_le_one
      rw [norm_one]
    exact ((mul_le_of_le_one_right (norm_nonneg _) h1).trans hz').trans
      (le_mul_of_one_le_left (by positivity) (by nlinarith))
  · intro i z hz
    rw [sub_self, norm_zero]; positivity
  · intro i z hz
    rw [sub_self, norm_zero]; positivity
  · intro t
    apply hM.add
    rw [IsHermitian, conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_ofReal,
      conjTranspose_one]

end
end MatrixDiscrepancy

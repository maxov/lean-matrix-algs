import Applications.Discrepancy.Curvature.Theory.Bridge
import Applications.Discrepancy.Analysis.Theory.Perturb

/-!
# A finite freeze step

Keep the coordinates fixed on the comparison path and use the margin M − t I.
The trace and all reciprocal slacks on this path are controlled by a single
analytic disk model. At the actual step we delete one sign, making its entire
contribution to the potential available to pay for the perturbation.
-/

namespace MatrixDiscrepancy
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]
variable {p : ℕ} {b : ℝ} {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {K M : Matrix δ δ ℂ} {x r : ι → ℝ}

/-- A positive slack forces a scale strictly larger than eight. -/
theorem Feas.eight (hf : Feas A K x r M) (i : ι) : 8 < r i := by
  have hx : x i ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg (x i)) (hf.cube i) 2
  have hs := hf.slack i
  unfold gap at hs
  have hm : 0 ≤ moment p (compMat (A i)) M := moment_nonneg hf.pd
  have hh : 25 < (r i)^2 / (4 - x i ^ 2) := by linarith only [hs, hm]
  rw [lt_div_iff₀ (by linarith : 0 < 4 - x i ^ 2)] at hh
  by_contra! he
  nlinarith [hf.pos i]

noncomputable local instance freezeStar : CStarAlgebra (Matrix δ δ ℂ) where

private lemma freeze_loss {Y : Matrix δ δ ℂ} (hY : Y.IsHermitian) (hn : ‖Y‖ ≤ 1)
    {v η : ℝ} (hv : |v| ≤ η) : v • Y ≤ η • (1 : Matrix δ δ ℂ) := by
  have h : IsSelfAdjoint (v • Y) := by
    change (v • Y)ᴴ = v • Y
    rw [conjTranspose_smul, star_trivial, hY.eq]
  have hl := h.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hl
  apply hl.trans
  apply smul_le_smul_of_nonneg_right _ zero_le_one
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) hn).trans hv

private lemma freeze_sum [DecidableEq ι] (i : ι) (f : ι → ℝ) :
    (∑ j, f j) = f i + ∑ j : {j // j ≠ i}, f j.val := by
  simpa using (Fintype.sum_subtype_add_sum_subtype (fun j => j = i) f).symm

/-- A sign within η of the desired value w can be deleted. The new state
is feasible with the reduced budget, and its potential is at least eight
below the value of the comparison curve at η. -/
theorem freeze_trial [DecidableEq ι]
    (hf : Feas A K x r M) (hv : value A x r M ≤ b) (hb : 18 ≤ b)
    (hd : (Fintype.card δ : ℝ) ≤ b) (hp : 2 ≤ p) (hpb : (p : ℝ) ≤ b)
    (i : ι) (hB : (B i).IsHermitian) (hn : ‖B i‖ ≤ 1) {η w : ℝ}
    (he : 0 < η) (hs : η ≤ 1 / (2 * b^9)) (hw : |x i - w| ≤ η) :
    Feas (B := fun j : {j // j ≠ i} => B j.val) (fun j => A j.val)
      (K - w • B i) (fun j => x j.val) (fun j => r j.val) (M - η • (1 : Matrix δ δ ℂ)) ∧
    ∃ f, DiskModel b f ∧ realPath f 0 = value A x r M ∧
      value (B := fun j : {j // j ≠ i} => B j.val) (fun j => A j.val)
        (fun j => x j.val) (fun j => r j.val) (M - η • (1 : Matrix δ δ ℂ)) ≤
        realPath f η - 8 := by
  have hb' : 0 < b := by linarith
  have ht : |η| ≤ 1 / b^9 := by
    rw [abs_of_pos he]
    exact hs.trans (one_div_le_one_div_of_le (by positivity) (by linarith [pow_pos hb' 9]))
  obtain ⟨f, hc⟩ := controlled_of_small hf hv hb hd hp hpb (freeze_small M x r hb hf.pd.isHermitian)
  have hm : M + (-(η : ℂ)) • (1 : Matrix δ δ ℂ) = M - η • (1 : Matrix δ δ ℂ) := by
    rw [neg_smul, Complex.coe_smul, sub_eq_add_neg]
  have hpd := hc.pd η ht
  have hsl := hc.slack η ht
  have hη := hc.eq η ht
  simp only [hm, Complex.ofReal_re] at hpd hsl hη
  refine ⟨⟨fun j => hf.cube j.val, fun j => hf.pos j.val, hpd, ?_, fun j => hsl j.val⟩,
    f, hc.disk, ?_, ?_⟩
  · have ht' := (hf.delete i).margin
    have hl := freeze_loss hB hn (v := w - x i) (η := η) (by rwa [abs_sub_comm])
    rw [sub_smul] at hl
    rw [sub_add_eq_add_sub, sub_le_iff_le_add]
    refine ht'.trans ?_
    calc
      K - x i • B i = K - w • B i + (w • B i - x i • B i) := by abel
      _ ≤ _ := add_le_add le_rfl hl
  · simpa using hc.eq 0 (by rw [abs_zero]; positivity)
  · rw [hη]
    unfold value
    conv_rhs => rw [freeze_sum i]
    have hg := inv_pos.mpr (hsl i)
    linarith only [hf.eight i, hg]

end MatrixDiscrepancy

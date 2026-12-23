import Applications.Discrepancy.Rounding.Theory.Branch

/-! The curvature estimate can be applied directly to a particular
column without relying on the (classical) direction from the existence proof. -/
namespace MatrixDiscrepancy
open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ] {p : ℕ}
variable {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {K : Matrix δ δ ℂ} {x r : ι → ℝ} {M : Matrix δ δ ℂ}

theorem curvature_of_unit (hp : 2 ≤ p)
    (hf : Feas A K x r M) {b : ℝ} (hb : 1 ≤ b) (hv : value A x r M ≤ b)
    (X U : ι → Matrix δ δ ℂ) (h u : ι → ℝ)
    (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian)
    (heq : ∀ i, (p:ℝ) • X i ^ 2 ≤ U i)
    (hunit : ∃ i, |h i| = 1 ∨ |u i| = 1)
    (ht : ∀ i, 25 * momentL p (compMat (A i)) M (∑ j, (h j • X j + u j • U j)) =
      2 * r i / (4 - x i ^ 2) * u i + 2 * x i * r i ^ 2 / (4 - x i ^ 2) ^ 2 * h i)
    (he : let V := ∑ i, (h i • X i + u i • U i)
          let L := totL p (fun i => compMat (A i)) M (fun i => gap (A i) (x i) (r i) M)
          (p:ℝ) * L (V * M⁻¹ * V) ≤
            (∑ i, (1 + L (U i)) * trialMass (r i) (h i) (u i)) / 32) :
    deriv (deriv (trialValue A M X U x r h u)) 0 ≤ -1 / (48 * b) := by
  have hps (i : ι) : (U i).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    apply le_trans _ (heq i)
    apply smul_nonneg (Nat.cast_nonneg _)
    simpa only [pow_two, (hX i).eq] using (posSemidef_conjTranspose_mul_self (X i)).nonneg
  let C := fun i => compMat (A i)
  let m := fun i => trialMass (r i) (h i) (u i)
  let N := trialM M X U r h u
  let V := trialV X U r h u
  let W := trialW U r h u
  let g := fun i => gap (A i) (x i) (r i) (N 0)
  let f := fun i t => moment p (C i) (N t)
  let df := fun i => momentL p (C i) (N 0) (V 0)
  let F := fun t => moment 1 1 (N t)
  have h0 : N 0 = M := trialM_zero M X U r h u
  have hvel : V 0 = ∑ i, (h i • X i + u i • U i) := trialV_zero X U r h u
  have hpd : (N 0).PosDef := h0.symm ▸ hf.pd
  have hder := trialM_deriv M X U r h u
  have hacc := trialV_deriv X U r h u
  have hm := combined_curvature_bound p hp C N V W hpd (trialV_herm X U r h u hX hU)
    hder hacc U m g rfl
  have hd' : 1 / b ≤ ∑ i, (1 + totL p C (N 0) g (U i)) * m i := by
    unfold g
    rw [h0]
    exact unit_weight_lower hf hb hv hps _ h u hunit
  obtain ⟨ddF, ddf, hddF, hddf, hneg⟩ := hm (by
    unfold g
    rw [h0, hvel]
    exact he)
  have hfd (i : ι) := moment_deriv_eventually p (C i) N V hpd hder
  have hFd := moment_deriv_eventually 1 1 N V hpd hder
  have hfin := hneg.trans (div_le_div_of_nonneg_right (neg_le_neg hd') (by norm_num))
  rw [show -(1 / b) / 48 = -1 / (48 * b) by ring] at hfin
  refine le_trans ?_ hfin
  refine barrier_second_le x r h u f df ddf F ddF hf.cube hf.pos ?_ ?_
    (fun i => (hfd i).self_of_nhds) hddf
    (fun i => (hfd i).mono fun _ h' => h'.differentiableAt)
    (hFd.mono fun _ h' => h'.differentiableAt) hddF
  · intro i
    unfold f
    rw [h0]
    exact hf.slack i
  · intro i
    unfold df
    rw [h0, hvel]
    exact ht i

end
end MatrixDiscrepancy

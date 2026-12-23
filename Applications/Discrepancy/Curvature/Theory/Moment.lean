import Applications.Discrepancy.Signing.Theory.Base

/-!
# From the normalized trace estimate to compressed moments

The margin M is positive definite at the base point. Put Z = M⁻¹ and R = √Z.
The change of variables uses the same fixed R at every point of the path.
The functional momentL is expressed in the original coordinates and uses
only matrix products, a matrix inverse and a trace.
-/

namespace MatrixDiscrepancy

open Matrix Filter Topology
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The p-th trace moment of a compressed inverse. -/
noncomputable def moment (p : ℕ) (Q M : Matrix ι ι ℂ) : ℝ :=
  ((Qᴴ * M⁻¹ * Q) ^ p).trace.re

/-- The negative first derivative, as a real-linear functional on matrix velocities. -/
noncomputable def momentL (p : ℕ) (Q M : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℝ] ℝ where
  toFun W := p * ((Qᴴ * M⁻¹ * Q) ^ (p-1) * (Qᴴ * M⁻¹ * W * M⁻¹ * Q)).trace.re
  map_add' := by
    intro X Y
    simp only [mul_add, add_mul, trace_add, Complex.add_re]
  map_smul' := by
    intro r X
    simp only [Matrix.mul_smul, Matrix.smul_mul, trace_smul, Complex.smul_re,
      RingHom.id_apply, smul_eq_mul]
    ring

theorem momentL_apply (p : ℕ) (Q M W : Matrix ι ι ℂ) :
    momentL p Q M W =
    p * ((Qᴴ * M⁻¹ * Q) ^ (p-1) * (Qᴴ * M⁻¹ * W * M⁻¹ * Q)).trace.re := rfl

theorem moment_nonneg {p : ℕ} {Q M : Matrix ι ι ℂ} (hM : M.PosDef) :
    0 ≤ moment p Q M :=
  ((hM.inv.posSemidef.conjTranspose_mul_mul_same Q).pow p).trace_nonneg.1

private lemma trace_product_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : 0 ≤ (A * B).trace.re := by
  have h := hB.conjTranspose_mul_mul_same (CFC.sqrt A)
  rw [(CFC.sqrt_nonneg A).posSemidef.isHermitian.eq] at h
  have ht := h.trace_nonneg
  rw [trace_mul_cycle, CFC.sqrt_mul_sqrt_self A hA.nonneg] at ht
  exact ht.1

theorem momentL_nonneg {p : ℕ} {Q M W : Matrix ι ι ℂ} (hM : M.PosDef)
    (hW : W.PosSemidef) : 0 ≤ momentL p Q M W := by
  rw [momentL_apply]
  refine mul_nonneg (Nat.cast_nonneg _) (trace_product_nonneg
    ((hM.inv.posSemidef.conjTranspose_mul_mul_same Q).pow _) ?_)
  have h := hW.conjTranspose_mul_mul_same (M⁻¹ * Q)
  rwa [conjTranspose_mul, hM.inv.isHermitian.eq, ← mul_assoc _ M⁻¹ Q] at h

private lemma trace_cyclic_power (X Y : Matrix ι ι ℂ) (p : ℕ) :
    ((X * Y) ^ p).trace = ((Y * X) ^ p).trace := by
  cases p with
  | zero => simp
  | succ n =>
    rw [pow_succ, ← mul_assoc, mul_pow_mul, trace_mul_cycle, ← pow_succ']

private lemma congr_inverse (R A : Matrix ι ι ℂ) (hR : IsUnit R.det) :
    R * Ring.inverse (R * A * R) * R = A⁻¹ := by
  rw [← nonsing_inv_eq_ringInverse, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.mul_nonsing_inv_cancel_left R _ hR, Matrix.nonsing_inv_mul_cancel_right R _ hR]

private lemma moment_whiten (p : ℕ) (Q R A : Matrix ι ι ℂ) (hR : IsUnit R.det) :
    moment p Q A = ((R * Q * (Qᴴ * R) * Ring.inverse (R * A * R)) ^ p).trace.re := by
  rw [mul_assoc (R * Q), trace_cyclic_power]
  simp only [mul_assoc]
  rw [← mul_assoc R (Ring.inverse _), ← mul_assoc _ R Q, ← mul_assoc R A R, congr_inverse R A hR]
  simp only [moment, mul_assoc]

private lemma momentL_whiten (n : ℕ) (Q M W R : Matrix ι ι ℂ) (hRR : R * R = M⁻¹) :
    momentL (n+1) Q M W =
      ((n+1 : ℕ) : ℝ) * ((R * Q * (Qᴴ * R)) ^ (n+1) * (R * W * R)).trace.re := by
  rw [momentL_apply, Nat.add_sub_cancel, pow_succ, ← mul_assoc _ (R * Q), mul_pow_mul]
  rw [mul_assoc (R * Q), mul_assoc (R * Q), trace_mul_comm (R * Q)]
  simp only [mul_assoc]
  have rr (B : Matrix ι ι ℂ) : R * (R * B) = M⁻¹ * B := by rw [← mul_assoc, hRR]
  simp only [rr]


private lemma sqrt_congr_one {M R : Matrix ι ι ℂ} (hM : M.PosDef)
    (hR : IsUnit R.det) (hRR : R * R = M⁻¹) : R * M * R = 1 := by
  have h : R * (R * M * R) = R * 1 := by
    rw [← mul_assoc, ← mul_assoc, hRR,
      Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), one_mul, mul_one]
  rw [← Matrix.nonsing_inv_mul_cancel_left R (R * M * R) hR, h,
    Matrix.nonsing_inv_mul_cancel_left R _ hR]

/-- The trace lemma for a general margin and a fixed compression. Along the
path M' = -V near zero, M''(0) = W. No commutativity or rank hypotheses
are required on Q or the velocities. -/
theorem moment_deriv_bound (p : ℕ) (hp : 1 ≤ p) (Q : Matrix ι ι ℂ)
    (M V : ℝ → Matrix ι ι ℂ) (W : Matrix ι ι ℂ) (hM : (M 0).PosDef)
    (hV : (V 0).IsHermitian) (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt M (-V t) t)
    (hW : HasDerivAt V (-W) 0) :
    HasDerivAt (fun t => moment p Q (M t)) (momentL p Q (M 0) (V 0)) 0 ∧
      ∃ a : ℝ, HasDerivAt (deriv (fun t => moment p Q (M t))) a 0 ∧
        a ≤ (p+1 : ℝ) * momentL p Q (M 0) (V 0 * (M 0)⁻¹ * V 0) - momentL p Q (M 0) W := by
  cases p with
  | zero => omega
  | succ n =>
    let R := CFC.sqrt (M 0)⁻¹
    have hRp : R.PosDef := hM.inv.isStrictlyPositive.sqrt.posDef
    have hR : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hRp.isUnit
    have hRh : Rᴴ = R := hRp.isHermitian.eq
    have hRR : R * R = (M 0)⁻¹ := CFC.sqrt_mul_sqrt_self _ hM.inv.posSemidef.nonneg
    let S := R * Q * (Qᴴ * R)
    have hS : S.PosSemidef := by
      simpa only [S, conjTranspose_mul, hRh] using posSemidef_self_mul_conjTranspose (R * Q)
    let T := R * V 0 * R
    have hT : T.IsHermitian := by
      simpa only [T, hRh] using isHermitian_conjTranspose_mul_mul R hV
    let N := fun t => R * M t * R
    let U := fun t => R * V t * R
    have hN : N 0 = 1 := sqrt_congr_one hM hR hRR
    have hU : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt N (-U t) t := by
      filter_upwards [h] with t ht
      simpa only [N, U, mul_neg, neg_mul] using (ht.const_mul R).mul_const R
    have hD : HasDerivAt U (-(R * W * R)) 0 := by
      simpa only [U, mul_neg, neg_mul] using (hW.const_mul R).mul_const R
    have hf : (fun t => moment (n+1) Q (M t)) =
        fun t => ((S * Ring.inverse (N t)) ^ (n+1)).trace.re :=
      funext fun t => moment_whiten _ Q R (M t) hR
    have hsq : R * (V 0 * (M 0)⁻¹ * V 0) * R = T ^ 2 := by
      rw [← hRR, pow_two]
      simp only [T, mul_assoc]
    rw [hf, momentL_whiten n Q _ _ R hRR, momentL_whiten n Q _ _ R hRR,
      momentL_whiten n Q _ _ R hRR, hsq]
    obtain ⟨hd, a, ha, hle⟩ :=
      curved_inverse_moment_bound S T (R * W * R) hS hT N U hN hU rfl hD n
    refine ⟨hd, a, ha, hle.trans (le_of_eq ?_)⟩
    unfold S
    push_cast
    ring


/-- First derivatives at a single point. Invertibility, rather than positive
definiteness, suffices for this calculation. -/
theorem moment_deriv (p : ℕ) (Q : Matrix ι ι ℂ) (M : ℝ → Matrix ι ι ℂ)
    (V : Matrix ι ι ℂ) {t : ℝ} (hM : IsUnit (M t))
    (h : HasDerivAt M (-V) t) :
    HasDerivAt (fun s => moment p Q (M s)) (momentL p Q (M t) V) t := by
  have hi : HasFDerivAt Ring.inverse _ (M t) :=
    hasFDerivAt_ringInverse (𝕜 := ℝ) hM.unit
  have hd : HasDerivAt (fun s => (M s)⁻¹) ((M t)⁻¹ * V * (M t)⁻¹) t := by
    simpa [nonsing_inv_eq_ringInverse, ← Ring.inverse_unit hM.unit, hM.unit_spec,
      Function.comp_def] using hi.comp_hasDerivAt t h
  cases p with
  | zero =>
    simpa [moment, momentL_apply] using hasDerivAt_const t ((1 : Matrix ι ι ℂ).trace.re)
  | succ n =>
    simpa only [moment, momentL_apply, Nat.add_sub_cancel, mul_assoc] using
      trace_pow_deriv ((hd.const_mul Qᴴ).mul_const Q) n

/-- Local invertibility at the base point implies the moment is differentiable
throughout a neighborhood, as needed to apply the second-order chain rule. -/
theorem moment_deriv_eventually (p : ℕ) (Q : Matrix ι ι ℂ) (M V : ℝ → Matrix ι ι ℂ)
    (hM : (M 0).PosDef) (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt M (-V t) t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun s => moment p Q (M s)) (momentL p Q (M t) (V t)) t := by
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (M t) :=
    h.self_of_nhds.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds hM.isUnit)
  filter_upwards [hu, h] with t ht hd
  exact moment_deriv p Q M _ ht hd

theorem moment_continuousAt (p : ℕ) (Q : Matrix ι ι ℂ) {M : Matrix ι ι ℂ}
    (hM : M.PosDef) : ContinuousAt (moment p Q) M := by
  have hi : ContinuousAt (fun A : Matrix ι ι ℂ => A⁻¹) M := by
    simp_rw [nonsing_inv_eq_ringInverse]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) hM.isUnit.unit).continuousAt
  have hQ : ContinuousAt (fun A : Matrix ι ι ℂ => (Qᴴ * A⁻¹ * Q) ^ p) M :=
    ((continuousAt_const.mul hi).mul continuousAt_const).pow p
  let L := Complex.reCLM.comp (traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  exact L.continuous.continuousAt.comp hQ

end MatrixDiscrepancy

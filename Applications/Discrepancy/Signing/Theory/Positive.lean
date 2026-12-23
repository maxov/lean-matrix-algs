import Applications.Discrepancy.Signing.Theory.State
import Applications.Discrepancy.Signing.Theory.Compression

/-!
## Bounds and openness for the free matrix margin

A uniform bound on the trace of the inverse gives a *closed* lower bound
on the margin, and every matrix satisfying this bound is positive definite.
-/

namespace MatrixDiscrepancy

open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {δ : Type} [Fintype δ] [DecidableEq δ]

noncomputable local instance matrixOpStarPos : CStarAlgebra (Matrix δ δ ℂ) where

theorem inv_lower {M : Matrix δ δ ℂ} {b : ℝ} (hb : 0 < b) (hM : M.PosDef)
    (hle : (M⁻¹).trace.re ≤ b) : b⁻¹ • (1 : Matrix δ δ ℂ) ≤ M := by
  let A := hM.isUnit.unit
  let B : (Matrix δ δ ℂ)ˣ := ⟨b • 1, b⁻¹ • 1,
    by rw [smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hb.ne', one_smul],
    by rw [smul_mul_assoc, one_mul, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]⟩
  have hA : 0 ≤ (A : Matrix δ δ ℂ) := hM.posSemidef.nonneg
  have hB : 0 ≤ (B : Matrix δ δ ℂ) := smul_nonneg hb.le zero_le_one
  change (↑B⁻¹ : Matrix δ δ ℂ) ≤ A
  apply (CStarAlgebra.inv_le_iff hB hA).mpr
  have h := (CStarAlgebra.norm_le_iff_le_algebraMap M⁻¹ hb.le
    hM.inv.posSemidef.nonneg).mp ((norm_le_trace hM.inv.posSemidef).trans hle)
  rw [Algebra.algebraMap_eq_smul_one, nonsing_inv_eq_ringInverse] at h
  rw [← Ring.inverse_unit A]
  exact h

omit [Fintype δ] in
theorem pd_of_lower {M : Matrix δ δ ℂ} {b : ℝ} (hb : 0 < b)
    (h : b⁻¹ • (1 : Matrix δ δ ℂ) ≤ M) : M.PosDef := by
  have hs := (PosDef.one (n := δ) (R := ℂ)).smul (inv_pos.mpr hb)
  simpa using hs.add_posSemidef (Matrix.le_iff.mp h)

theorem margin_bound {M N : Matrix δ δ ℂ} (hM : M.PosDef) (h : M ≤ N) :
    ‖M‖ ≤ N.trace.re := by
  have htr := (Complex.le_def.mp (Matrix.le_iff.mp h).trace_nonneg).1
  rw [trace_sub, Complex.sub_re, Complex.zero_re] at htr
  exact (norm_le_trace hM.posSemidef).trans (sub_nonneg.mp htr)

theorem pd_eventually (M : ℝ → Matrix δ δ ℂ) (h0 : (M 0).PosDef)
    (hc : ContinuousAt M 0) (h : ∀ t, (M t).IsHermitian) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (M t).PosDef := by
  let b := max 1 ((M 0)⁻¹).trace.re
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hl := inv_lower hb h0 (le_max_right _ _)
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), ‖M 0 - M t‖ < b⁻¹ / 2 := by
    apply ((continuousAt_const.sub hc).norm).eventually (gt_mem_nhds _)
    simpa using (show 0 < b⁻¹ / 2 by positivity)
  filter_upwards [hsmall] with t ht
  have hd : IsSelfAdjoint (M 0 - M t) := (h 0).sub (h t)
  have hu := hd.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hu
  have hbound : M 0 - M t ≤ (b⁻¹ / 2) • (1 : Matrix δ δ ℂ) :=
    hu.trans (smul_le_smul_of_nonneg_right ht.le zero_le_one)
  have hhalf : (b⁻¹ / 2) • (1 : Matrix δ δ ℂ) ≤ M t := by
    apply le_of_add_le_add_left (a := (b⁻¹ / 2) • (1 : Matrix δ δ ℂ))
    rw [← add_smul, add_halves]
    exact hl.trans (sub_le_iff_le_add.mp hbound)
  have hs := (PosDef.one (n := δ) (R := ℂ)).smul (by positivity : 0 < b⁻¹ / 2)
  simpa using hs.add_posSemidef (Matrix.le_iff.mp hhalf)

end MatrixDiscrepancy

import Applications.Discrepancy.Signing.Theory.Base
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp

namespace MatrixDiscrepancy
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {δ : Type} [Fintype δ] [DecidableEq δ]

noncomputable local instance matrixOpStar : CStarAlgebra (Matrix δ δ ℂ) where

private theorem spectrum_le_trace {Z : Matrix δ δ ℂ} (hZ : Z.PosSemidef) {e : ℝ}
    (he : e ∈ spectrum ℝ Z) : e ≤ Z.trace.re := by
  rw [hZ.1.spectrum_real_eq_range_eigenvalues] at he
  obtain ⟨i, rfl⟩ := he
  rw [hZ.1.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.single_le_sum (f := hZ.1.eigenvalues)
    (fun k _ => hZ.eigenvalues_nonneg k) (Finset.mem_univ i)

theorem norm_le_trace {Z : Matrix δ δ ℂ} (hZ : Z.PosSemidef) : ‖Z‖ ≤ Z.trace.re := by
  rcases isEmpty_or_nonempty δ with h | h
  · rw [Subsingleton.elim Z 0]
    simp
  exact spectrum_le_trace hZ (CStarAlgebra.norm_mem_spectrum_of_nonneg Z hZ.nonneg)

theorem norm_pow_le_trace {Z : Matrix δ δ ℂ} (hZ : Z.PosSemidef) {p : ℕ} (hp : 0 < p) :
    ‖Z‖ ^ p ≤ (Z ^ p).trace.re := by
  rcases isEmpty_or_nonempty δ with h | h
  · rw [Subsingleton.elim Z 0, zero_pow hp.ne']
    simp [hp.ne']
  exact spectrum_le_trace (hZ.pow p)
    (spectrum.pow_mem_pow Z p (CStarAlgebra.norm_mem_spectrum_of_nonneg Z hZ.nonneg))

omit [DecidableEq δ] in
theorem trace_idempotent {Q : Matrix δ δ ℂ} (hQQ : Q * Q = Q) : Q.trace.re = Q.rank := by
  have h : LinearMap.IsProj (LinearMap.range Q.mulVecLin) Q.mulVecLin := by
    rw [LinearMap.isProj_range_iff_isIdempotentElem]
    change Q.mulVecLin ∘ₗ Q.mulVecLin = Q.mulVecLin
    exact (mulVecLin_mul Q Q).symm.trans (congrArg mulVecLin hQQ)
  have ht : Q.trace = (Q.rank : ℂ) := by
    rw [← Matrix.trace_mulVecLin_eq, ← Matrix.finrank_range_mulVecLin]
    exact h.trace
  rw [ht, Complex.natCast_re]

theorem initial_moment {Q : Matrix δ δ ℂ} {p : ℕ} (hp : 2 ≤ p) (_hQ : Q.IsHermitian)
    (hQQ : Q * Q = Q) (hrank : Q.rank ≤ 2^p) :
    (((8:ℝ) • (Q * ((1/16:ℝ) • (1 : Matrix δ δ ℂ)) * Q)) ^ p).trace.re ≤ 1 := by
  have hidem : IsIdempotentElem Q := hQQ
  rw [mul_smul_comm, mul_one, smul_mul_assoc, hQQ, smul_smul,
    show (8:ℝ) * (1 / 16) = 1/2 by norm_num, smul_pow,
    hidem.pow_eq (show p ≠ 0 by omega), trace_smul, Complex.smul_re,
    trace_idempotent hQQ, smul_eq_mul]
  calc
    _ ≤ (1 / 2 : ℝ) ^ p * 2^p := mul_le_mul_of_nonneg_left (by exact_mod_cast hrank) (by positivity)
    _ = 1 := by rw [← mul_pow]; norm_num

private theorem moment_scalar {p : ℕ} {x r a f : ℝ} (hp : 2 ≤ p) (hx : |x| ≤ 1)
    (hr : 0 < r) (ha : 0 ≤ a) (hf : (8*a)^p ≤ f)
    (hslack : 25 * (1 + f) < r^2 / (4 - x^2)) : a ≤ r / 64 := by
  have hx2 : x^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have ha2 : (8*a)^2 ≤ 1 + f := by
    by_cases h : 1 ≤ 8 * a
    · linarith only [(pow_le_pow_right₀ h hp).trans hf]
    · have hfa := (pow_nonneg (show 0 ≤ 8*a by positivity) p).trans hf
      have h2 := pow_le_pow_left₀ (show 0 ≤ 8*a by positivity) (le_of_not_ge h) 2
      linarith
  have h3 := (lt_div_iff₀ (show 0 < 4 - x ^ 2 by linarith)).mp hslack
  have h4 : 25 * (8*a)^2 * 3 < r^2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_left ha2 (by norm_num))
      (show 3 ≤ 4 - x^2 by linarith) (by norm_num) (by nlinarith)).trans_lt h3
  nlinarith [sq_nonneg a]

/-- Moment control on a single active sign suffices to control the inverse
restricted to its supporting subspace, irrespective of the ambient dimension. -/
theorem local_compression {Q Z : Matrix δ δ ℂ} {p : ℕ} {x r : ℝ}
    (hp : 2 ≤ p) (hZ : Z.PosSemidef) (hQ : Q.IsHermitian)
    (hx : |x| ≤ 1) (hr : 0 < r)
    (hslack : 25 * (1 + (((8 : ℝ) • (Q * Z * Q)) ^ p).trace.re) < r^2 / (4 - x^2)) :
    Q * Z * Q ≤ (r / 64) • (1 : Matrix δ δ ℂ) := by
  have h : (Q * Z * Q).PosSemidef := by
    simpa only [hQ.eq] using hZ.conjTranspose_mul_mul_same Q
  have hp' : 0 < p := by omega
  have hpow := norm_pow_le_trace (h.smul (show (0 : ℝ) ≤ 8 by norm_num)) hp'
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)] at hpow
  have hnorm := moment_scalar hp hx hr (norm_nonneg _) hpow hslack
  simpa only [Algebra.algebraMap_eq_smul_one] using
    (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity : 0 ≤ r / 64) h.nonneg).mp hnorm

private theorem supported_bound {Q Z A : Matrix δ δ ℂ} {c : ℝ}
    (h : Q * Z * Q ≤ c • (1 : Matrix δ δ ℂ)) (hQ : Q.IsHermitian)
    (hA : A.IsHermitian) (hQA : Q*A=A) : A * Z * A ≤ c • (A^2) := by
  have hAQ : A * Q = A := by
    simpa only [conjTranspose_mul, hA.eq, hQ.eq] using congrArg conjTranspose hQA
  have k := star_left_conjugate_le_conjugate h A
  rw [star_eq_conjTranspose, hA.eq, ← mul_assoc, ← mul_assoc, hAQ, mul_assoc,
    hQA, mul_smul_comm, mul_one, smul_mul_assoc, ← pow_two] at k
  exact k

private theorem sq_le_scalar {U : Matrix δ δ ℂ} {b : ℝ}
    (hu : U.PosSemidef) (hbound : U ≤ b • (1 : Matrix δ δ ℂ)) : U^2 ≤ b • U := by
  let R := CFC.sqrt U
  have hr : R.IsHermitian := (CFC.sqrt_nonneg U).posSemidef.isHermitian
  have hr2 : R * R = U := CFC.sqrt_mul_sqrt_self _ hu.nonneg
  have h := star_left_conjugate_le_conjugate hbound R
  rw [star_eq_conjTranspose, hr.eq, mul_smul_comm, mul_one, smul_mul_assoc, hr2] at h
  have eq : R * U * R = U ^ 2 := by
    rw [← hr2, pow_two]
    simp only [mul_assoc]
  rwa [eq] at h

/-- The two positive axis costs after multiplication by p. No positivity
assumption on X is required. Positivity of U follows from the square bound. -/
theorem axis_bounds {Q Z X U : Matrix δ δ ℂ} {p : ℕ} {x r : ℝ}
    (hp : 2 ≤ p) (hZ : Z.PosSemidef) (hQ : Q.IsHermitian) (_hQQ : Q * Q = Q)
    (hX : X.IsHermitian) (hU : U.IsHermitian) (hQX : Q*X=X) (hQU : Q*U=U)
    (heq : (p:ℝ) • X^2 ≤ U) (hbound : U ≤ (4 / ((p:ℝ)*r^2)) • (1 : Matrix δ δ ℂ))
    (hx : |x| ≤ 1) (hr : 0 < r)
    (hslack : 25 * (1 + (((8 : ℝ) • (Q * Z * Q)) ^ p).trace.re) < r^2 / (4 - x^2)) :
    U.PosSemidef ∧ (p:ℝ) • (X * Z * X) ≤ (r / 64) • U ∧
      (p:ℝ) • (U * Z * U) ≤ ((4 / r) /64) • U := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hcmp := local_compression hp hZ hQ hx hr hslack
  have h0 : U.PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    apply le_trans _ heq
    apply smul_nonneg hp'.le
    simpa only [pow_two, hX.eq] using (posSemidef_conjTranspose_mul_self X).nonneg
  refine ⟨h0, ?_, ?_⟩
  · have h := smul_le_smul_of_nonneg_left (supported_bound hcmp hQ hX hQX) hp'.le
    rw [smul_comm (p:ℝ) (r/64)] at h
    exact h.trans (smul_le_smul_of_nonneg_left heq (by positivity))
  · have h2 := sq_le_scalar h0 hbound
    calc
      _ ≤ (p:ℝ) • ((r / 64) • (U^2)) :=
        smul_le_smul_of_nonneg_left (supported_bound hcmp hQ hU hQU) hp'.le
      _ ≤ (p:ℝ) • ((r / 64) • ((4 / ((p:ℝ)*r^2)) • U)) :=
        smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_left h2 (by positivity)) hp'.le
      _ = _ := by
        rw [smul_smul, smul_smul]
        congr 1
        field_simp

end MatrixDiscrepancy

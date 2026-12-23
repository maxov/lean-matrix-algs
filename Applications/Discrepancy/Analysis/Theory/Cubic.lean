import Applications.Discrepancy.Analysis.Theory.Quantitative
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace MatrixDiscrepancy
open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

/-!
# Cubic rounding errors and the derivatives of the barrier

For each fixed trial, the rounding error divided by the cube of the trial
size is held constant. Introducing an independent scalar a for its amplitude
gives a smooth function of two variables near (0,0). Restricting to (t,t³)
or to (t,0) gives the same first and second derivatives at zero.
-/

private theorem pair_deriv {a b : ℝ → ℝ} {da db t : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) :
    HasDerivAt (fun s => (a s, b s)) (da, db) t := by
  simpa using (ha.hasFDerivAt.prodMk hb.hasFDerivAt).hasDerivAt

/-- Chain rule along a curve with initial tangent (1,0) and zero
acceleration, leaving the Hessian in bilinear form. -/
private theorem derivatives_on_path {F : ℝ × ℝ → ℝ} (hF : ContDiffAt ℝ 2 F 0)
    (g d : ℝ → ℝ × ℝ) (hg : g 0 = 0)
    (h : ∀ t, HasDerivAt g (d t) t) (hd : d 0 = (1, 0))
    (hdd : HasDerivAt d 0 0) :
    deriv (F ∘ g) 0 = fderiv ℝ F 0 (1, 0) ∧
    deriv (deriv (F ∘ g)) 0 = (fderiv ℝ (fderiv ℝ F) 0 (1, 0)) (1, 0) := by
  have hF' : ContDiffAt ℝ 2 F (g 0) := hg.symm ▸ hF
  have h1 : deriv (F ∘ g) =ᶠ[𝓝 (0 : ℝ)] fun t => (fderiv ℝ F (g t)) (d t) := by
    filter_upwards [(h 0).continuousAt.tendsto.eventually (hF'.eventually (by norm_num))]
      with t ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (h t)).deriv
  have hF'' : ContDiffAt ℝ 1 (fderiv ℝ F) (g 0) := hF'.fderiv_right (by norm_num)
  have h2 := ((hF''.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt 0
    (h 0)).clm_apply hdd
  have he := (h2.congr_of_eventuallyEq h1).deriv
  exact ⟨by simpa only [hg, hd] using h1.self_of_nhds,
    by simpa only [hg, hd, map_zero, add_zero] using he⟩

theorem cubic_restriction {F : ℝ × ℝ → ℝ} (hF : ContDiffAt ℝ 2 F 0) :
    deriv (fun t => F (t, t^3)) 0 = deriv (fun t => F (t, 0)) 0 ∧
    deriv (deriv (fun t => F (t, t^3))) 0 = deriv (deriv (fun t => F (t, 0))) 0 := by
  have hlin := derivatives_on_path hF (fun t => (t, 0)) (fun _ => (1, 0)) rfl
    (fun t => pair_deriv (hasDerivAt_id' t) (hasDerivAt_const t 0)) rfl (hasDerivAt_const 0 _)
  have hcube := derivatives_on_path hF (fun t => (t, t^3)) (fun t => (1, 3*t^2))
    (by simp) (fun t => pair_deriv (hasDerivAt_id' t) (by
      simpa using (hasDerivAt_id' t).fun_pow 3)) (by simp) (by
      have d2 : HasDerivAt (fun t : ℝ => 3*t^2) 0 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_mul 3
      exact pair_deriv (hasDerivAt_const 0 1) d2)
  exact ⟨hcube.1.trans hlin.1.symm, hcube.2.trans hlin.2.symm⟩

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ] {p : ℕ}
variable {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {K : Matrix δ δ ℂ} {x r : ι → ℝ} {M : Matrix δ δ ℂ}

private theorem moment_smooth (k : ℕ) (Q : Matrix δ δ ℂ)
    {N : ℝ × ℝ → Matrix δ δ ℂ} (hN : ContDiffAt ℝ 2 N 0)
    (hm : (N 0).PosDef) : ContDiffAt ℝ 2 (fun z => moment k Q (N z)) 0 := by
  have hi : ContDiffAt ℝ 2 (fun z => (N z)⁻¹) 0 := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (contDiffAt_ringInverse ℝ hm.isUnit.unit).comp 0 hN
  let tr := Complex.reCLM.comp (traceLinearMap δ ℝ ℂ).toContinuousLinearMap
  have hpow : ContDiffAt ℝ 2 (fun z => (Qᴴ * (N z)⁻¹ * Q)^k) 0 :=
    ((contDiffAt_const.mul hi).mul contDiffAt_const).pow k
  exact tr.contDiff.contDiffAt.comp 0 hpow

private theorem value_smooth (A : ∀ i, SpectralCap (B i) p)
    (N : ℝ × ℝ → Matrix δ δ ℂ) (y s : ℝ × ℝ → ι → ℝ)
    (hN : ContDiffAt ℝ 2 N 0) (hy : ∀ i, ContDiffAt ℝ 2 (fun z => y z i) 0)
    (hs : ∀ i, ContDiffAt ℝ 2 (fun z => s z i) 0)
    (hf : Feas A K (y 0) (s 0) (N 0)) :
    ContDiffAt ℝ 2 (fun z => value A (y z) (s z) (N z)) 0 := by
  have hm := moment_smooth 1 1 hN hf.pd
  have hg (i : ι) :
      ContDiffAt ℝ 2 (fun z => gap (A i) (y z i) (s z i) (N z)) 0 := by
    have hsq : y 0 i ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hf.cube i) 2
    have ha : 4 - y 0 i ^ 2 ≠ 0 := by linarith
    have hb : ContDiffAt ℝ 2 (fun z => s z i ^ 2 / (4 - y z i ^ 2)) 0 :=
      ((hs i).pow 2).div (contDiffAt_const.sub ((hy i).pow 2)) ha
    have hi := moment_smooth p (compMat (A i)) hN hf.pd
    exact hb.sub (contDiffAt_const.mul (contDiffAt_const.add hi))
  unfold value
  apply hm.add
  exact ContDiffAt.sum fun i _ => (hs i).add ((hg i).inv (hf.slack i).ne')

/-- Arbitrary fixed cubic errors in the active coordinates, scales and
matrix margin preserve both derivatives of the model at the center. The
coefficient of the cubic term may be different for each trial. -/
theorem cubic_derivatives (hf : Feas A K x r M)
    (X U : ι → Matrix δ δ ℂ) (h u ex er : ι → ℝ) (E : Matrix δ δ ℂ) :
    let f := fun t : ℝ => value A (fun i => x i + t * h i + t^3 * ex i)
      (fun i => trialScale (r i) (h i) (u i) t + t^3 * er i)
      (trialM M X U r h u t + t^3 • E)
    deriv f 0 = deriv (trialValue A M X U x r h u) 0 ∧
    deriv (deriv f) 0 = deriv (deriv (trialValue A M X U x r h u)) 0 := by
  let y := fun z : ℝ × ℝ => fun i => x i + z.1 * h i + z.2 * ex i
  let s := fun z : ℝ × ℝ => fun i => trialScale (r i) (h i) (u i) z.1 + z.2 * er i
  let N := fun z : ℝ × ℝ => trialM M X U r h u z.1 + z.2 • E
  have ha : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => z.1) 0 := contDiffAt_fst
  have hb : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => z.2) 0 := contDiffAt_snd
  have hy (i : ι) : ContDiffAt ℝ 2 (fun z => y z i) 0 :=
    (contDiffAt_const.add (ha.mul contDiffAt_const)).add (hb.mul contDiffAt_const)
  have hs (i : ι) : ContDiffAt ℝ 2 (fun z => s z i) 0 :=
    ((contDiffAt_const.add (ha.mul contDiffAt_const)).sub
        (((ha.pow 2).div_const 24).mul contDiffAt_const)).add (hb.mul contDiffAt_const)
  have hN : ContDiffAt ℝ 2 N 0 :=
    ((contDiffAt_const.sub (ha.smul contDiffAt_const)).add
        (((ha.pow 2).div_const 2).smul contDiffAt_const)).add (hb.smul contDiffAt_const)
  have hf0 : Feas A K (y 0) (s 0) (N 0) := by
    simpa [y, s, N, trialScale, trialM_zero] using hf
  have hcomp := cubic_restriction (value_smooth A N y s hN hy hs hf0)
  simpa only [y, s, N, zero_mul, zero_smul, add_zero, trialValue] using! hcomp

end
end MatrixDiscrepancy

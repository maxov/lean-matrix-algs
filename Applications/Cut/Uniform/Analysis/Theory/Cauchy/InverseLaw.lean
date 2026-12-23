/- Fourier inversion converts the transform of a two-sided exponential
   into the characteristic function of a probability density. -/
import Applications.Cut.Uniform.Analysis.Theory.Cauchy.Basic
import Mathlib.Analysis.Fourier.Inversion
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped FourierTransform Real
namespace UniformCut.Cauchy

theorem invert (f : ℝ → ℝ) (g : ℝ → ℂ)
    (nn : ∀ x, 0 ≤ f x) (fm : Measurable f) (fi : Integrable f)
    (gc : Continuous g) (gi : Integrable g)
    (eq : 𝓕 g = fun x => (f x : ℂ)) (t : ℝ) :
    charFun (volume.withDensity (fun x => ENNReal.ofReal (f x))) t =
      g (t/(2*π)) := by
  have fg : Integrable (𝓕 g) := by rw [eq]; exact fi.ofReal
  have h := congrFun (gc.fourierInv_fourier_eq gi fg) (t/(2*π))
  rw [eq, Real.fourierInv_eq'] at h
  refine Eq.trans ?_ h
  rw [charFun_apply,integral_withDensity_eq_integral_toReal_smul
      fm.ennreal_ofReal (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp only [ENNReal.toReal_ofReal (nn _),
     Complex.real_smul,smul_eq_mul]
  rw [show t / (2*π) = ((2*π)⁻¹ : ℝ) • t by simp [div_eq_mul_inv, mul_comm],
    real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2:ℝ)*π ≠ 0),
    one_mul]
  exact mul_comm _ _

theorem rescale (t : ℝ) :
    -2 * π * |t/(2*π)| = -|t| := by
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*π)]
  field_simp

end UniformCut.Cauchy

/-
  Build the standard scalar Cauchy distribution from its Lebesgue density.
  Normalization and the absolute-value CDF use the arctangent primitive.
-/
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
namespace UniformCut.Cauchy
open MeasureTheory

def pdf (x : ℝ) : ℝ := 1 / (Real.pi * (1 + x^2))

def law : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (pdf x))

theorem pdf_pos (x : ℝ) : 0 < pdf x := by
  unfold pdf
  positivity

theorem pdf_continuous : Continuous pdf := by
  unfold pdf
  exact continuous_const.div (continuous_const.mul (continuous_const.add (continuous_id.pow 2)))
    (fun x => by change Real.pi * (1 + x ^ 2) ≠ 0; positivity)

private theorem factor :
    pdf = fun x : ℝ => Real.pi⁻¹ * (1 + x^2)⁻¹ := by
  funext x
  rw [pdf, one_div, mul_inv_rev, mul_comm]

theorem pdf_integrable : Integrable pdf := by
  rw [factor]
  exact integrable_inv_one_add_sq.const_mul _

theorem integral_pdf : (∫ x, pdf x) = 1 := by
  rw [factor, integral_const_mul, integral_univ_inv_one_add_sq, inv_mul_cancel₀ Real.pi_ne_zero]

theorem law_apply (s : Set ℝ) :
    law s = ENNReal.ofReal (∫ x in s, pdf x) := by
  rw [law,withDensity_apply' _ s,ofReal_integral_eq_lintegral_ofReal pdf_integrable.restrict
    (ae_of_all _ (fun x => (pdf_pos x).le))]

instance law_probability : IsProbabilityMeasure law where
  measure_univ := by rw [law_apply, setIntegral_univ, integral_pdf, ENNReal.ofReal_one]

theorem cdf (a : ℝ) (ha : 0 ≤ a) :
    law.real {x | |x| ≤ a} = 2*Real.arctan a/Real.pi := by
  have interval : {x : ℝ | |x| ≤ a} = Set.Icc (-a) a := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  have pos : 0 ≤ ∫ x in Set.Icc (-a) a, pdf x :=
    integral_nonneg fun x => (pdf_pos x).le
  rw [interval, measureReal_def, law_apply, ENNReal.toReal_ofReal pos, factor, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self ha),
    integral_inv_one_add_sq, Real.arctan_neg]
  ring

theorem lower_tail (x : ℝ) :
    law.real (Set.Iio x) = 1/2 + Real.arctan x / Real.pi := by
  have pos : 0 ≤ ∫ t in Set.Iio x, pdf t := integral_nonneg fun t => (pdf_pos t).le
  rw [Measure.real,law_apply,ENNReal.toReal_ofReal pos,factor,integral_const_mul,
    ← integral_Iic_eq_integral_Iio,integral_Iic_inv_one_add_sq]
  field_simp
  ring

/-- Pass from expectation under the scalar law to an ordinary integral. -/
theorem integral_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) :
    (∫ x, f x ∂law) = ∫ x, pdf x • f x := by
  rw [law, integral_withDensity_eq_integral_toReal_smul pdf_continuous.measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (pdf_pos _).le]

end UniformCut.Cauchy

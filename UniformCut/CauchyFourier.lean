/-
  The elementary Fourier pair exp(-2π|t|) and 1/(π(1+x²)).
  Inversion can now give the characteristic function in probability's
  normalization from the Cauchy density.
-/
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
namespace UniformCut.Cauchy
open MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

def lap (t : ℝ) : ℂ := Complex.exp (↑(-2*Real.pi*|t| : ℝ))

theorem lap_continuous : Continuous lap := by
  unfold lap
  fun_prop

private def wave (x t : ℝ) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * ⟪t,x⟫ : ℝ)) * Complex.I) * lap t

private def left (x : ℝ) : ℂ := 2 * Real.pi * (1 - x * Complex.I)
private def right (x : ℝ) : ℂ := -2 * Real.pi * (1 + x * Complex.I)

private theorem growth (x : ℝ) : 0 < (left x).re := by
  simp [left,Complex.mul_re,Complex.mul_im,Real.pi_pos]

private theorem decay (x : ℝ) : (right x).re < 0 := by
  simp [right,Complex.mul_re,Complex.mul_im,Real.pi_pos]

private theorem on_left (x : ℝ) :
    EqOn (wave x) (fun t : ℝ => Complex.exp (left x * t)) (Iic 0) := by
  intro t ht
  unfold wave lap left
  rw [← Complex.exp_add, abs_of_nonpos (mem_Iic.mp ht), RCLike.inner_apply,conj_trivial]
  push_cast
  congr 1
  ring

private theorem on_right (x : ℝ) :
    EqOn (wave x) (fun t : ℝ => Complex.exp (right x * t)) (Ioi 0) := by
  intro t ht
  unfold wave lap right
  rw [← Complex.exp_add, abs_of_pos (mem_Ioi.mp ht), RCLike.inner_apply,conj_trivial]
  push_cast
  congr 1
  ring

private theorem integrate_left (x : ℝ) : IntegrableOn (wave x) (Iic 0) :=
  (integrableOn_exp_mul_complex_Iic (growth x) 0).congr_fun (on_left x).symm measurableSet_Iic

private theorem integrate_right (x : ℝ) : IntegrableOn (wave x) (Ioi 0) :=
  (integrableOn_exp_mul_complex_Ioi (decay x) 0).congr_fun (on_right x).symm measurableSet_Ioi

theorem lap_integrable : Integrable lap := by
  have same : wave 0 = lap := by ext t; simp [wave]
  rw [← same, ← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  exact ⟨integrate_left 0,integrate_right 0⟩

private theorem simplify (x : ℝ) :
    (1:ℂ) / left x + (-1:ℂ) / right x = ((1/(Real.pi*(1+x^2)) : ℝ) : ℂ) := by
  have hl : left x ≠ 0 := by
    intro h
    have := growth x
    simp [h] at this
  have hr : right x ≠ 0 := by
    intro h
    have := decay x
    simp [h] at this
  have hd : ((Real.pi*(1+x^2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [Complex.ofReal_div,Complex.ofReal_one,div_add_div _ _ hl hr,
    div_eq_div_iff (mul_ne_zero hl hr) hd]
  unfold left right
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem transform : 𝓕 lap = fun x : ℝ => ((1/(Real.pi*(1+x^2)) : ℝ) : ℂ) := by
  funext x
  rw [Real.fourier_eq']
  change (∫ t, wave x t) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi (integrate_left x) (integrate_right x),
    setIntegral_congr_fun measurableSet_Iic (on_left x),
    setIntegral_congr_fun measurableSet_Ioi (on_right x),
    integral_exp_mul_complex_Iic (growth x), integral_exp_mul_complex_Ioi (decay x)]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  exact simplify x

end UniformCut.Cauchy

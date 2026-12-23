/-
  The Cauchy projection law. The input measure on the line is specified
  by its characteristic function. The proof uses convolution, without
  assuming integrability or a finite variance of the projections.
-/
import Algorithms.Cut.Common.Theory.FiniteSum
import Applications.Cut.Uniform.Analysis.Theory.RealSpec
import Mathlib.Probability.Distributions.Gaussian.Real

noncomputable section
namespace UniformCut.RealCut
open CutCertificate MeasureTheory ProbabilityTheory

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {ν : Measure ℝ} [IsProbabilityMeasure ν]

private theorem abs_total (xs : List V) (a : V → ℝ) :
    0 ≤ total xs (fun i => |a i|) := by
  induction xs with
  | nil => exact le_refl _
  | cons i l ih => exact add_nonneg (abs_nonneg _) ih

variable [DecidableEq V]

variable [IsProbabilityMeasure μ]

/-- A finite linear combination of independent standard Cauchy coordinates
    has scale exactly the sum of the absolute values of the coefficients.
    The zero scale gives the point mass at zero. -/
theorem cauchy_projection {X : Ω → V → ℝ} (vs : List V) (nd : vs.Nodup)
    (indep : iIndepFun (fun i ω => X ω i) μ)
    (coord : ∀ i, μ.map (fun ω => X ω i) = ν)
    (law : ∀ t : ℝ, charFun ν t = Complex.exp (-(↑|t| : ℂ)))
    (coeff : V → ℝ) :
    μ.map (fun ω => total vs (fun i => coeff i * X ω i)) =
      ν.map (fun z => total vs (fun i => |coeff i|) * z) := by
  let Y := fun i ω => coeff i * X ω i
  have hm (i : V) : AEMeasurable (fun ω => X ω i) μ := by
    by_contra h
    have hv := law 1
    rw [← coord i, Measure.map_of_not_aemeasurable_of_ne_zero h (NeZero.ne _), charFun_dirac] at hv
    have e := congrArg norm hv
    simp [Complex.norm_exp] at e
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1:ℝ) < 0)).ne e.symm
  have scaled (i : V) : μ.map (Y i) = ν.map (coeff i * ·) := by
    change μ.map ((coeff i * ·) ∘ (fun ω => X ω i)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable (measurable_id'.const_mul _).aemeasurable (hm i),
      coord]
  have meas (i : V) : AEMeasurable (Y i) μ := (hm i).const_mul _
  have ind : iIndepFun Y μ :=
    indep.comp (fun i x => coeff i * x) (fun _ => measurable_id'.const_mul _)
  induction vs with
  | nil =>
    simp only [total,zero_mul]
    rw [Measure.map_const, Measure.map_const, measure_univ, measure_univ]
  | cons i xs ih =>
    obtain ⟨fresh,ndl⟩ := List.nodup_cons.mp nd
    have ind' := ind.indepFun_finsetSum_of_notMem₀ meas
      (show i ∉ xs.toFinset by simpa using fresh)
    let Z := fun ω => total xs (fun j => coeff j * X ω j)
    rw [←show Z = ∑ j ∈ xs.toFinset, Y j from total_fun_toFinset xs ndl Y] at ind'
    have hZ : AEMeasurable Z μ := by
      rw [show Z = ∑ j ∈ xs.toFinset, Y j from total_fun_toFinset xs ndl Y]
      exact Finset.aemeasurable_sum _ (fun j _ => meas j)
    change μ.map (Y i + Z) = ν.map ((|coeff i| + total xs (fun j => |coeff j|)) * ·)
    rw [ind'.symm.map_add_eq_map_conv_map₀', scaled i, show μ.map Z = _ from ih ndl]
    · refine Measure.ext_of_charFun ?_
      funext t
      rw [charFun_conv, charFun_map_mul, charFun_map_mul, charFun_map_mul, law, law, law,
        ←Complex.exp_add, abs_mul, abs_mul, abs_mul, abs_of_nonneg (abs_total xs coeff),
        abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_total xs coeff))]
      congr 1
      simp only [Complex.ofReal_mul,Complex.ofReal_add]
      ring
    · exact meas i
    · exact hZ
    · infer_instance
    · infer_instance

end UniformCut.RealCut

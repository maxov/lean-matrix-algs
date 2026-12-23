/- Discharge both scalar hypotheses of the Cauchy sketch. -/
import Applications.Cut.Uniform.Analysis.Theory.Cauchy.InverseLaw
import Applications.Cut.Uniform.Analysis.Theory.Cauchy.Density
import Applications.Cut.Uniform.Analysis.Theory.Cauchy.Fourier

noncomputable section
namespace UniformCut.Cauchy
open MeasureTheory ProbabilityTheory RealCut

theorem characteristic (t : ℝ) : charFun law t = Complex.exp (-(↑|t| : ℂ)) := by
  have eq := invert pdf lap (fun x => (pdf_pos x).le) pdf_continuous.measurable
    pdf_integrable lap_continuous lap_integrable transform t
  rw [lap, rescale, Complex.ofReal_neg] at eq
  exact eq

theorem standard : StandardCauchy law := ⟨cdf, characteristic⟩

end UniformCut.Cauchy

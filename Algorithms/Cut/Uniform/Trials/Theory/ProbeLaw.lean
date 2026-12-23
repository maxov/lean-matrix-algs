import Algorithms.Cut.Uniform.Trials.Theory.CoordinateRisk
import Algorithms.Foundations.Approximation.Arctan
import Algorithms.Foundations.Approximation.Gaussian

/-! A finite arithmetic sampler for the Gaussian starting vector
and the active Cauchy columns. Each coordinate uses a fixed-width
word and a logarithmic number of approximate CDF evaluations. -/
noncomputable section
namespace UniformCut.Grid.Coordinates
open Work Observed MeasureTheory RAMLib.Approximation

def cauchy (b : ℕ) (x : ℝ) := 1/2 + Arctan.normalized b x

theorem cauchy_error (b : ℕ) (x : ℝ) :
    |cauchy b x - Cauchy.law.real (Set.Iio x)| ≤ 1/2^b := by
  rw [Cauchy.lower_tail,cauchy,add_sub_add_left_eq_sub]
  exact Arctan.normalized_error b x

def probes (n m r : ℕ) := law n m r (Gaussian.cdf (width r)) (cauchy (width r))

theorem probes_risk {n m : ℕ} {src dst : Fin m → Fin n} {u : Fin m → ℝ}
    {t : ℝ} {F : Sides.Side ℝ (List.finRange n)}
    (G : Graph (List.finRange n) (List.finRange m) src dst) (hn : 2 ≤ n)
    (cert : Clipping.Certificate (List.finRange n) (List.finRange m) src dst u t F)
    (d c : ℕ) (s : Plan G) :
    let r := precision n d c
    (probes n m r).mean (fun z => SC.miss (Safe s r z)) ≤ 5*share r :=
  risk G hn cert d c s (Gaussian.cdf_error _) (cauchy_error _)

end UniformCut.Grid.Coordinates

import Applications.Discrepancy.Signing.Theory.State

/-!
# Feasibility near an interior minimizer

In the interior, the finitely many strict inequalities persist in a common
neighborhood. The matrix budget may be tight, so the trial must certify it
directly. This separates the role of the affine majorant from continuity.
-/

namespace MatrixDiscrepancy

open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ] {p : ℕ}

theorem gap_continuousAt {α : Type} [TopologicalSpace α] {D : Matrix δ δ ℂ}
    (a : SpectralCap D p) {w : α} {x r : α → ℝ} {M : α → Matrix δ δ ℂ}
    (hx : ContinuousAt x w) (hr : ContinuousAt r w) (hM : ContinuousAt M w)
    (hc : |x w| ≤ 1) (hm : (M w).PosDef) :
    ContinuousAt (fun v => gap a (x v) (r v) (M v)) w := by
  have hs : (x w)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hc 2
  have hne : 4 - (x w)^2 ≠ 0 := by linarith
  have hd : ContinuousAt (fun t => 4 - (x t)^2) w := continuousAt_const.sub (hx.pow 2)
  exact ((hr.pow 2).div hd hne).sub
    (continuousAt_const.mul
      (continuousAt_const.add ((moment_continuousAt p (compMat a) hm).comp hM)))

variable {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {K : Matrix δ δ ℂ} {x r : ι → ℝ} {M : Matrix δ δ ℂ}

theorem local_min_of_best (hf : Feas A K x r M) (hb : IsBest A K x r M)
    (hint : ∀ i, |x i| < 1) (Y S : ℝ → ι → ℝ) (N : ℝ → Matrix δ δ ℂ)
    (hY : ∀ i, ContinuousAt (fun t => Y t i) 0)
    (hS : ∀ i, ContinuousAt (fun t => S t i) 0)
    (hN : ContinuousAt N 0) (hY0 : Y 0 = x) (hS0 : S 0 = r) (hN0 : N 0 = M)
    (hpd : ∀ᶠ t in 𝓝 (0 : ℝ), (N t).PosDef)
    (hmargin : ∀ t, N t + (∑ i, (A i).H (Y t i) (S t i)) ≤ K) :
    IsLocalMin (fun t => value A (Y t) (S t) (N t)) 0 := by
  subst x r M
  have hcube : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, |Y t i| < 1 := by
    exact eventually_all.mpr fun i =>
      (hY i).abs.eventually_lt continuousAt_const (hint i)
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < S t i := by
    exact eventually_all.mpr fun i =>
      continuousAt_const.eventually_lt (hS i) (hf.pos i)
  have hgap : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, 0 < gap (A i) (Y t i) (S t i) (N t) := by
    exact eventually_all.mpr fun i => continuousAt_const.eventually_lt
      (gap_continuousAt (A i) (hY i) (hS i) hN (hf.cube i) hf.pd) (hf.slack i)
  change ∀ᶠ t in 𝓝 (0 : ℝ), value A (Y 0) (S 0) (N 0) ≤ value A (Y t) (S t) (N t)
  filter_upwards [hcube, hpos, hgap, hpd] with t hc hr hg hm
  exact hb _ _ _ ⟨fun i => (hc i).le, hr, hm, hmargin t, hg⟩

end MatrixDiscrepancy

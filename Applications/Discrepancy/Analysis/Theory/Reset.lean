import Applications.Discrepancy.Signing.Theory.State
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Recomputing the margin after an update

A larger feasible margin can only improve the potential. This follows
by differentiating the scalar trace along a positive semidefinite
increment, without requiring matrix powers to be operator monotone.
Consequently a trial can be analyzed with a free margin, while the
stored state only needs x and r together with the remaining problem data.
-/

namespace MatrixDiscrepancy
open Matrix Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]
variable {p : ℕ} {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {K M N : Matrix δ δ ℂ} {x r : ι → ℝ}

/-- A compressed inverse trace moment decreases weakly when the margin
increases in the positive semidefinite order. -/
theorem moment_antitone (p : ℕ) (Q : Matrix δ δ ℂ) (hM : M.PosDef) (h : M ≤ N) :
    moment p Q N ≤ moment p Q M := by
  let W := N - M
  let P := fun t : ℝ => M + t • W
  let f := fun t : ℝ => moment p Q (P t)
  have hw : W.PosSemidef := Matrix.le_iff.mp h
  have hp (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (P t).PosDef :=
    hM.add_posSemidef (hw.smul ht.1)
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt f (momentL p Q (P t) (-W)) t := by
    refine moment_deriv p Q P (-W) (hp t ht).isUnit ?_
    simpa only [P, one_smul, neg_neg] using ((hasDerivAt_id' t).smul_const W).const_add M
  have ha : AntitoneOn f (Icc (0:ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv, map_neg, neg_nonpos]
      exact momentL_nonneg (hp t (interior_subset ht)) hw
  have he := ha (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa [f, P, W] using he

/-- Enlarging the margin within the budget preserves every constraint
and decreases the potential weakly. -/
theorem Feas.enlarge (hf : Feas A K x r M) {N : Matrix δ δ ℂ} (h : M ≤ N)
    (hn : N + (∑ i, (A i).H (x i) (r i)) ≤ K) :
    Feas A K x r N ∧ value A x r N ≤ value A x r M := by
  have hpd : N.PosDef := by simpa using hf.pd.add_posSemidef (Matrix.le_iff.mp h)
  have hg (i : ι) : gap (A i) (x i) (r i) M ≤ gap (A i) (x i) (r i) N := by
    unfold gap
    apply sub_le_sub le_rfl
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (moment_antitone p _ hf.pd h)) (by norm_num)
  refine ⟨⟨hf.cube, hf.pos, hpd, hn, fun i => (hf.slack i).trans_le (hg i)⟩,
    add_le_add (moment_antitone 1 1 hf.pd h) ?_⟩
  exact Finset.sum_le_sum fun i _ => add_le_add le_rfl (inv_anti₀ (hf.slack i) (hg i))

/-- The maximal margin is determined entirely by the current coordinates,
scales, budget and cap functions. It need not be carried from the last step. -/
theorem Feas.reset (hf : Feas A K x r M) :
    let N := K - ∑ i, (A i).H (x i) (r i)
    Feas A K x r N ∧ value A x r N ≤ value A x r M :=
  hf.enlarge (le_sub_iff_add_le.mpr hf.margin) (by rw [sub_add_cancel])

end MatrixDiscrepancy

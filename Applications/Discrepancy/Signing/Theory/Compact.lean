import Applications.Discrepancy.Signing.Theory.Positive
import Applications.Discrepancy.Signing.Theory.Local

/-!
# Compact sublevels for the free margin formulation
The global trace and reciprocal slacks bound the distances to the excluded
parts of the boundary. An upper bound on M follows from the uncapped
linear contribution, even with the free matrix slack.
-/
namespace MatrixDiscrepancy
open Matrix Filter Topology Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]
variable {p : ℕ} {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {K M : Matrix δ δ ℂ} {x r : ι → ℝ}
noncomputable local instance compactStar : CStarAlgebra (Matrix δ δ ℂ) where

theorem Feas.scale_lower (hf : Feas A K x r M) (i : ι) : 1 ≤ r i := by
  have hx : x i ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg (x i)) (hf.cube i) 2
  have hs := hf.slack i
  unfold gap at hs
  have hm : 0 ≤ moment p (compMat (A i)) M := moment_nonneg hf.pd
  have hh : 25 < (r i)^2 / (4 - x i ^ 2) := by linarith
  rw [lt_div_iff₀ (by linarith : 0 < 4 - x i ^ 2)] at hh
  by_contra! he
  nlinarith [hf.pos i]

theorem Feas.boundary_bounds {b : ℝ} (hf : Feas A K x r M) (hb : 0 < b)
    (hv : value A x r M ≤ b) :
    b⁻¹ • (1 : Matrix δ δ ℂ) ≤ M ∧
    ∀ i, r i ≤ b ∧ b⁻¹ ≤ gap (A i) (x i) (r i) M := by
  let f (i : ι) := r i + (gap (A i) (x i) (r i) M)⁻¹
  have h (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ f i :=
    add_nonneg (hf.pos i).le (inv_pos.mpr (hf.slack i)).le
  change moment 1 1 M + (∑ i, f i) ≤ b at hv
  have hm : 0 ≤ moment 1 1 M := moment_nonneg hf.pd
  constructor
  · apply inv_lower hb hf.pd
    have hh : moment 1 1 M ≤ b := (le_add_of_nonneg_right (Finset.sum_nonneg h)).trans hv
    simpa [moment] using hh
  · intro i
    have hi := (Finset.single_le_sum h (Finset.mem_univ i)).trans
      ((le_add_of_nonneg_left hm).trans hv)
    exact ⟨(le_add_of_nonneg_right (inv_pos.mpr (hf.slack i)).le).trans hi,
      (inv_le_comm₀ hb (hf.slack i)).mpr ((le_add_of_nonneg_left (hf.pos i).le).trans hi)⟩

theorem Feas.upper_bound (hf : Feas A K x r M) :
    ‖M‖ ≤ K.trace.re + ∑ i, |(B i).trace.re| := by
  have hle : M + (∑ i, x i • B i) ≤ K :=
    (add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
      (A i).lower _ _ (hf.cube i) (hf.pos i))).trans hf.margin
  have h := margin_bound hf.pd (le_sub_iff_add_le.mpr hle)
  refine h.trans ?_
  rw [trace_sub, Complex.sub_re, trace_sum, Complex.re_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [trace_smul, Complex.smul_re, smul_eq_mul]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  apply (neg_le_abs _).trans
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hf.cube i)

private abbrev Pt (ι δ : Type) := (ι → ℝ) × (ι → ℝ) × Matrix δ δ ℂ

private def sublevel (A : ∀ i, SpectralCap (B i) p) (K : Matrix δ δ ℂ) (b : ℝ) :
    Set (Pt ι δ) := {v | Feas A K v.1 v.2.1 v.2.2 ∧ value A v.1 v.2.1 v.2.2 ≤ b}

private theorem value_cont {v : Pt ι δ} (h : Feas A K v.1 v.2.1 v.2.2) :
    ContinuousAt (fun w : Pt ι δ => value A w.1 w.2.1 w.2.2) v := by
  have hM : ContinuousAt (fun w : Pt ι δ => w.2.2) v := by fun_prop
  unfold value
  refine ContinuousAt.add ((moment_continuousAt 1 1 h.pd).comp (f := fun w : Pt ι δ => w.2.2) hM) ?_
  refine tendsto_finsetSum Finset.univ fun i _ => ?_
  have hx : ContinuousAt (fun w : Pt ι δ => w.1 i) v := by fun_prop
  have hr : ContinuousAt (fun w : Pt ι δ => w.2.1 i) v := by fun_prop
  exact hr.add ((gap_continuousAt (A i) hx hr hM (h.cube i) h.pd).inv₀ (h.slack i).ne')

private theorem level_closed {b : ℝ} (hb : 0 < b) :
    IsClosed (sublevel A K b) := by
  apply isClosed_of_closure_subset
  intro v hv
  let S := sublevel A K b
  have : (𝓝[S] v).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hv
  have he : ∀ᶠ w in 𝓝[S] v, Feas A K w.1 w.2.1 w.2.2 ∧ value A w.1 w.2.1 w.2.2 ≤ b :=
    eventually_mem_nhdsWithin
  have hx (i : ι) : ContinuousAt (fun w : Pt ι δ => w.1 i) v := by fun_prop
  have hr (i : ι) : ContinuousAt (fun w : Pt ι δ => w.2.1 i) v := by fun_prop
  have hM : ContinuousAt (fun w : Pt ι δ => w.2.2) v := by fun_prop
  have cube (i : ι) : |v.1 i| ≤ 1 :=
    le_of_tendsto ((hx i).abs.continuousWithinAt (s := S)) (he.mono fun _ h => h.1.cube i)
  have pos (i : ι) : 0 < v.2.1 i :=
    zero_lt_one.trans_le (ge_of_tendsto ((hr i).continuousWithinAt (s := S))
      (he.mono fun _ h => h.1.scale_lower i))
  have pd : v.2.2.PosDef :=
    pd_of_lower hb (ge_of_tendsto (hM.continuousWithinAt (s := S))
      (he.mono fun _ h => (h.1.boundary_bounds hb h.2).1))
  have slack (i : ι) : 0 < gap (A i) (v.1 i) (v.2.1 i) v.2.2 := by
    have hg := gap_continuousAt (A i) (hx i) (hr i) hM (cube i) pd
    exact (inv_pos.mpr hb).trans_le (ge_of_tendsto (hg.continuousWithinAt (s := S))
      (he.mono fun _ h => ((h.1.boundary_bounds hb h.2).2 i).2))
  have cap : Continuous (fun w : Pt ι δ => ∑ i, (A i).H (w.1 i) (w.2.1 i)) := by
    apply continuous_finsetSum
    intro i _
    exact (A i).contH.comp (f := fun w : Pt ι δ => (w.1 i, w.2.1 i)) (by fun_prop)
  have budget := le_of_tendsto ((hM.add cap.continuousAt).continuousWithinAt (s := S))
    (he.mono fun _ h => h.1.margin)
  have good : Feas A K v.1 v.2.1 v.2.2 := ⟨cube, pos, pd, budget, slack⟩
  exact ⟨good, le_of_tendsto ((value_cont good).continuousWithinAt (s := S))
    (he.mono fun _ h => h.2)⟩

private theorem level_compact {b : ℝ} (hb : 0 < b) :
    IsCompact (sublevel A K b) := by
  let R := max 1 (max b (K.trace.re + ∑ i, |(B i).trace.re|))
  apply (isCompact_closedBall (0 : Pt ι δ) R).of_isClosed_subset (level_closed hb)
  intro v hv
  obtain ⟨hf, h⟩ := hv
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
  refine max_le (le_trans ?_ (le_max_left _ _)) (le_trans (max_le_max (show ‖v.2.1‖ ≤ b from ?_) hf.upper_bound)
    (le_max_right _ _))
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      simpa only [Real.norm_eq_abs] using hf.cube i
  · refine (pi_norm_le_iff_of_nonneg hb.le).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_of_pos (hf.pos i)]
    exact ((hf.boundary_bounds hb h).2 i).1

/-- Minimize over a single nonempty sublevel. Any point of lower value
would already belong to this sublevel. -/
theorem exists_best (hf : Feas A K x r M) :
    ∃ y s N, Feas A K y s N ∧ IsBest A K y s N := by
  let b := max 1 (value A x r M)
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have ne : (sublevel A K b).Nonempty := ⟨(x,r,M), hf, le_max_right _ _⟩
  have hc : ContinuousOn (fun v : Pt ι δ => value A v.1 v.2.1 v.2.2) (sublevel A K b) :=
    fun _ h => (value_cont h.1).continuousWithinAt
  obtain ⟨v, hv, hm⟩ := (level_compact hb).exists_isMinOn ne hc
  refine ⟨_, _, _, hv.1, ?_⟩
  intro y s N hy
  rcases le_total (value A y s N) b with h | h
  · exact (isMinOn_iff.mp hm) (y,s,N) ⟨hy,h⟩
  · exact hv.2.trans h

end MatrixDiscrepancy

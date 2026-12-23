import Applications.Discrepancy.Curvature.Theory.Bridge
import Applications.Discrepancy.Analysis.Theory.Perturb
import Applications.Discrepancy.Analysis.Theory.Snap
import Applications.Discrepancy.Analysis.Theory.Cubic

/-!
# One orientation of a rounded movement

All increments use the dyadic mesh at the chosen scale. The matrix budget
is updated by the actual rounded increments through the affine majorant.

For a fixed scale we write the rounding errors as cubic perturbations.
The resulting analytic path has the unrounded first and second derivatives
at zero and passes through the actual rounded trial at the chosen step.
-/

namespace MatrixDiscrepancy
open Matrix Metric Filter Topology StepCount
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {ι δ : Type}

def moveX (k : ℕ) (x h : ι → ℝ) (i : ι) : ℝ :=
  x i + rnd k (step k * h i)

def moveR (k : ℕ) (r h u : ι → ℝ) (i : ι) : ℝ :=
  r i + rnd k (trialScale (r i) (h i) (u i) (step k) - r i)

private def exMove (k : ℕ) (h : ι → ℝ) (i : ι) : ℝ :=
  err k (step k * h i)

private def erMove (k : ℕ) (r h u : ι → ℝ) (i : ι) : ℝ :=
  err k (trialScale (r i) (h i) (u i) (step k) - r i)

private lemma cy_step (k : ℕ) (x h : ι → ℝ) (i : ι) :
    cy x h (exMove k h) i (step k) = ↑(moveX k x h i) := by
  rw [cy_real, moveX, rnd_eq, ← add_assoc]
  rfl

private lemma cs_step (k : ℕ) (r h u : ι → ℝ) (i : ι) :
    cs r h u (erMove k r h u) i (step k) = ↑(moveR k r h u i) := by
  rw [cs_real, moveR, rnd_eq, ← add_assoc, add_sub_cancel]
  rfl

variable [Fintype ι]

def moveM (k : ℕ) (M : Matrix δ δ ℂ) (X U : ι → Matrix δ δ ℂ)
    (x r h u : ι → ℝ) : Matrix δ δ ℂ :=
  M - ∑ i, ((moveX k x h i - x i) • X i + (moveR k r h u i - r i) • U i)

private lemma cD_step (k : ℕ) (M : Matrix δ δ ℂ) (X U : ι → Matrix δ δ ℂ)
    (x r h u : ι → ℝ) :
    M + cD X U x r h u (exMove k h) (erMove k r h u) (step k) = moveM k M X U x r h u := by
  rw [moveM, sub_eq_add_neg M]
  simp only [cD, cy_step, cs_step, ← Complex.ofReal_sub, Complex.coe_smul]

variable [Fintype δ] [DecidableEq δ] {p : ℕ} {b : ℝ}
variable {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {K M : Matrix δ δ ℂ} {x r : ι → ℝ}

/-- The exact budget comparison uses the touching affine bound at the base
point, even when a different branch is active at the rounded candidate. -/
theorem moveM_margin (hf : Feas A K x r M) (k : ℕ) (X U : ι → Matrix δ δ ℂ)
    (h u : ι → ℝ) (haff : ∀ i (y s : ℝ), (A i).H y s ≤
      (A i).H (x i) (r i) + ((y - x i) • X i + (s - r i) • U i)) :
    moveM k M X U x r h u +
      (∑ i, (A i).H (moveX k x h i) (moveR k r h u i)) ≤ K := by
  apply (add_le_add_right (Finset.sum_le_sum fun i _ =>
    haff i (moveX k x h i) (moveR k r h u i)) _).trans
  rw [Finset.sum_add_distrib, moveM]
  apply le_trans _ hf.margin
  exact le_of_eq (by abel)

private lemma controlled_center (hf : Feas A K x r M) (hb : 0 < b)
    (X U : ι → Matrix δ δ ℂ) (h u ex er : ι → ℝ) {f : ℂ → ℂ}
    (hc : Controlled A b M (cy x h ex) (cs r h u er) (cD X U x r h u ex er) f) :
    realPath f 0 = value A x r M ∧
    deriv (realPath f) 0 = deriv (trialValue A M X U x r h u) 0 ∧
    deriv (deriv (realPath f)) 0 = deriv (deriv (trialValue A M X U x r h u)) 0 := by
  let G := fun t : ℝ => value A (fun i => x i + t * h i + t^3 * ex i)
    (fun i => trialScale (r i) (h i) (u i) t + t^3 * er i)
    (trialM M X U r h u t + t^3 • cE X U ex er)
  have heq : realPath f =ᶠ[𝓝 (0 : ℝ)] G := by
    filter_upwards [closedBall_mem_nhds (0 : ℝ) (by positivity : 0 < 1 / b^9)] with t ht
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    simpa only [G, cy_real, cs_real, Complex.ofReal_re, cD_real] using hc.eq t ht
  have hder := cubic_derivatives hf X U h u ex er (cE X U ex er)
  refine ⟨heq.self_of_nhds.trans ?_, heq.deriv_eq.trans hder.1, heq.deriv.deriv_eq.trans hder.2⟩
  simp [G, trialM_zero, trialScale]

/-- A legal rounded candidate lies on a bounded analytic path with the same
first two derivatives as the unrounded trial. -/
theorem rounded_trial (hf : Feas A K x r M) (hv : value A x r M ≤ b)
    (hb : 18 ≤ b) (hd : (Fintype.card δ : ℝ) ≤ b) (hp : 2 ≤ p) (hpb : (p : ℝ) ≤ b)
    (hn : 4 * (Fintype.card ι : ℝ) ≤ b) (k : ℕ) (hs : step k ≤ 1/(2*b^9))
    (hroom : ∀ i, |x i| + step k ≤ 1) (X U : ι → Matrix δ δ ℂ) (h u : ι → ℝ)
    (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian)
    (hx : ∀ i, ‖X i‖ ≤ 1) (hu : ∀ i, ‖U i‖ ≤ 1) (hvel : ∀ i, |h i| ≤ 1 ∧ |u i| ≤ 1)
    (haff : ∀ i (y s : ℝ), (A i).H y s ≤ (A i).H (x i) (r i) +
      ((y - x i) • X i + (s - r i) • U i)) :
    let y := moveX k x h
    let s := moveR k r h u
    let N := moveM k M X U x r h u
    let F := trialValue A M X U x r h u
    Feas A K y s N ∧ ∃ f, DiskModel b f ∧ realPath f 0 = value A x r M ∧
      deriv (realPath f) 0 = deriv F 0 ∧ deriv (deriv (realPath f)) 0 = deriv (deriv F) 0 ∧
      value A y s N = realPath f (step k) := by
  intro y s N F
  have hb0 : 0 < b := by linarith
  have hr (i : ι) : 1 ≤ r i ∧ r i ≤ b :=
    ⟨hf.scale_lower i, ((hf.boundary_bounds hb0 hv).2 i).1⟩
  have he (i : ι) : |exMove k h i| ≤ 1 / 2 ∧ |erMove k r h u i| ≤ 1 / 2 :=
    ⟨err_bound k _, err_bound k _⟩
  have hsmall := cubic_small M X U x r h u (exMove k h) (erMove k r h u)
    hb hn hf.pd.isHermitian hX hU hx hu hr hvel he
  obtain ⟨f, hc⟩ := controlled_of_small hf hv hb hd hp hpb hsmall
  obtain ⟨h0,h1,h2⟩ := controlled_center hf hb0 X U h u _ _ hc
  have hstep : |step k| ≤ 1 / b^9 := by
    rw [abs_of_pos (step_pos k)]
    apply hs.trans
    exact one_div_le_one_div_of_le (by positivity) (by linarith [show 0 < b^9 by positivity])
  refine ⟨⟨?_, ?_, ?_, moveM_margin hf k X U h u haff, ?_⟩, f, hc.disk, h0,h1,h2,?_⟩
  · intro i
    exact (abs_add_le (x i) (rnd k (step k * h i))).trans
      ((add_le_add_right (rnd_bound k (hvel i).1) _).trans (hroom i))
  · intro i
    simpa only [s, cs_step, Complex.ofReal_re] using hc.pos (step k) hstep i
  · simpa only [N, cD_step] using hc.pd (step k) hstep
  · intro i
    simpa only [y, s, N, cy_step, cs_step, Complex.ofReal_re, cD_step] using hc.slack (step k) hstep i
  · simpa only [y, s, N, cy_step, cs_step, Complex.ofReal_re, cD_step] using (hc.eq (step k) hstep).symm

end
end MatrixDiscrepancy

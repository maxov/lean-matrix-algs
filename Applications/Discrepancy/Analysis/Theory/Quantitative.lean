import Applications.Discrepancy.Signing.Theory.Existence
import Applications.Discrepancy.Analysis.Theory.Unit
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Quantitative curvature on the matrix trial

For every feasible point in a potential sublevel, we construct a path
with infinity-normalized velocity. Its curvature is bounded away from
zero in terms of the sublevel alone. No minimizer is used here.
-/

namespace MatrixDiscrepancy
open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ] {p : ℕ}
variable {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {K : Matrix δ δ ℂ} {x r : ι → ℝ} {M : Matrix δ δ ℂ}

theorem unit_weight_lower (hf : Feas A K x r M) {b : ℝ} (hb : 1 ≤ b)
    (hv : value A x r M ≤ b) {U : ι → Matrix δ δ ℂ} (hU : ∀ i, (U i).PosSemidef)
    (g : ι → ℝ) (h u : ι → ℝ) (he : ∃ i, |h i| = 1 ∨ |u i| = 1) :
    1 / b ≤ ∑ i, (1 + totL p (fun j => compMat (A j)) M g (U i)) *
      trialMass (r i) (h i) (u i) := by
  have hp : 0 < b := zero_lt_one.trans_le hb
  have hm (i : ι) : 0 ≤ trialMass (r i) (h i) (u i) := by
    unfold trialMass
    have := hf.pos i
    positivity
  have hL (i : ι) := totL_nonneg (p := p) (C := fun j => compMat (A j)) (g := g) hf.pd (hU i)
  obtain ⟨i, hi⟩ := he
  refine le_trans ?_ (Finset.single_le_sum (s := Finset.univ)
    (fun j _ => mul_nonneg (add_nonneg zero_le_one (hL j)) (hm j)) (Finset.mem_univ i))
  refine le_trans ?_ (le_mul_of_one_le_left (hm i) (le_add_of_nonneg_right (hL i)))
  unfold trialMass
  have hri := hf.pos i
  rcases hi with hi | hi
  · rw [← sq_abs (h i), hi, one_pow, mul_one]
    exact (div_le_self zero_le_one hb).trans ((hf.scale_lower i).trans
      (le_add_of_nonneg_right (by positivity)))
  · rw [← sq_abs (u i), hi, one_pow, mul_one]
    apply le_add_of_nonneg_of_le (by positivity)
    have hi' := ((hf.boundary_bounds hp hv).2 i).1
    rw [div_le_div_iff₀ hp hri]
    linarith

def trialValue (A : ∀ i, SpectralCap (B i) p) (M : Matrix δ δ ℂ)
    (X U : ι → Matrix δ δ ℂ) (x r h u : ι → ℝ) (t : ℝ) :=
  value A (fun i => x i + t * h i) (fun i => trialScale (r i) (h i) (u i) t)
    (trialM M X U r h u t)

theorem trialValue_zero (A : ∀ i, SpectralCap (B i) p) (M : Matrix δ δ ℂ)
    (X U : ι → Matrix δ δ ℂ) (x r h u : ι → ℝ) :
    trialValue A M X U x r h u 0 = value A x r M := by
  simp [trialValue, trialScale, trialM_zero]

theorem flip_curvature (f : ℝ → ℝ) :
    deriv f 0 = -deriv (fun t => f (-t)) 0 ∧
    deriv (deriv (fun t => f (-t))) 0 = deriv (deriv f) 0 := by
  have h : deriv (fun t => f (-t)) = fun t => -deriv f (-t) := funext fun _ => deriv_comp_neg _ _
  rw [h, deriv.fun_neg, deriv_comp_neg]
  simp

/-- The derivative estimate needed for backtracking. The budget inequality
holds for every parameter value. The remaining feasibility conditions
must be checked separately when taking a finite step. -/
theorem normalized_trial [DecidableEq ι] [Nonempty ι] (hp : 2 ≤ p)
    (hf : Feas A K x r M) {b : ℝ} (hb : 1 ≤ b) (hv : value A x r M ≤ b) :
    ∃ (X U : ι → Matrix δ δ ℂ) (h u : ι → ℝ),
      (∀ i, (X i).IsHermitian) ∧ (∀ i, (U i).IsHermitian) ∧
      (∀ i, |h i| ≤ 1 ∧ |u i| ≤ 1) ∧ (∃ i, |h i| = 1 ∨ |u i| = 1) ∧
      (∀ i, (p:ℝ) • X i ^ 2 ≤ U i) ∧
      (∀ i, U i ≤ (4 / ((p:ℝ) * r i ^ 2)) • (1 : Matrix δ δ ℂ)) ∧
      (∀ i (y s : ℝ), (A i).H y s ≤
        (A i).H (x i) (r i) + ((y - x i) • X i + (s - r i) • U i)) ∧
      (∀ t, trialM M X U r h u t +
        (∑ i, (A i).H (x i + t * h i) (trialScale (r i) (h i) (u i) t)) ≤ K) ∧
      deriv (deriv (trialValue A M X U x r h u)) 0 ≤ -1 / (48 * b) := by
  choose X U hX hU hQX hQU heq hbound haff using
    fun i => (A i).slopes (x i) (r i) (hf.cube i) (hf.pos i)
  obtain ⟨h, u, ht, hu, hunit, _, he⟩ :=
    select_unit_direction hp hf X U hX hU hQX hQU heq hbound
  refine ⟨X, U, h, u, hX, hU, hu, hunit, heq, hbound, haff, trialM_margin X U h u hf haff, ?_⟩
  have hps (i : ι) : (U i).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    apply le_trans _ (heq i)
    apply smul_nonneg (Nat.cast_nonneg _)
    simpa only [pow_two, (hX i).eq] using (posSemidef_conjTranspose_mul_self (X i)).nonneg
  let C := fun i => compMat (A i)
  let m := fun i => trialMass (r i) (h i) (u i)
  let N := trialM M X U r h u
  let V := trialV X U r h u
  let W := trialW U r h u
  let g := fun i => gap (A i) (x i) (r i) (N 0)
  let f := fun i t => moment p (C i) (N t)
  let df := fun i => momentL p (C i) (N 0) (V 0)
  let F := fun t => moment 1 1 (N t)
  have h0 : N 0 = M := trialM_zero M X U r h u
  have hvel : V 0 = ∑ i, (h i • X i + u i • U i) := trialV_zero X U r h u
  have hpd : (N 0).PosDef := h0.symm ▸ hf.pd
  have hder := trialM_deriv M X U r h u
  have hacc := trialV_deriv X U r h u
  have hm := combined_curvature_bound p hp C N V W hpd (trialV_herm X U r h u hX hU)
    hder hacc U m g rfl
  have hd' : 1 / b ≤ ∑ i, (1 + totL p C (N 0) g (U i)) * m i := by
    unfold g
    rw [h0]
    exact unit_weight_lower hf hb hv hps _ h u hunit
  obtain ⟨ddF, ddf, hddF, hddf, hneg⟩ := hm (by
    unfold g
    rw [h0, hvel]
    exact he)
  have hfd (i : ι) := moment_deriv_eventually p (C i) N V hpd hder
  have hFd := moment_deriv_eventually 1 1 N V hpd hder
  have hfin := hneg.trans (div_le_div_of_nonneg_right (neg_le_neg hd') (by norm_num))
  rw [show -(1 / b) / 48 = -1 / (48 * b) by ring] at hfin
  refine le_trans ?_ hfin
  refine barrier_second_le x r h u f df ddf F ddF hf.cube hf.pos ?_ ?_
    (fun i => (hfd i).self_of_nhds) hddf
    (fun i => (hfd i).mono fun _ h' => h'.differentiableAt)
    (hFd.mono fun _ h' => h'.differentiableAt) hddF
  · intro i
    unfold f
    rw [h0]
    exact hf.slack i
  · intro i
    unfold df
    rw [h0, hvel]
    exact ht i

end
end MatrixDiscrepancy

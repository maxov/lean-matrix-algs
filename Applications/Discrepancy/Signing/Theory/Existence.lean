import Applications.Discrepancy.Signing.Theory.Compact
import Applications.Discrepancy.Signing.Theory.Init
import Applications.Discrepancy.Curvature.Theory.Trial

/-!
# From a minimizing state to the original signing theorem
Choose a touching affine upper bound for each cap just at the minimizer.
The proof never differentiates a minimum, nor does it assume that the
rank of a Jacobian stays constant on a neighborhood.
-/

namespace MatrixDiscrepancy
open Filter Topology Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ] {p : ℕ}
variable {B : ι → Matrix δ δ ℂ} {A : ∀ i, SpectralCap (B i) p}
variable {K : Matrix δ δ ℂ} {x r : ι → ℝ} {M : Matrix δ δ ℂ}

theorem trial_local_min (hf : Feas A K x r M) (hb : IsBest A K x r M)
    (hint : ∀ i, |x i| < 1) (X U : ι → Matrix δ δ ℂ) (h u : ι → ℝ)
    (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian)
    (haff : ∀ i (y s : ℝ), (A i).H y s ≤
      (A i).H (x i) (r i) + ((y - x i) • X i + (s - r i) • U i)) :
    IsLocalMin (fun t => value A (fun i => x i + t * h i)
      (fun i => trialScale (r i) (h i) (u i) t) (trialM M X U r h u t)) 0 := by
  refine local_min_of_best hf hb hint (fun t i => x i + t * h i)
    (fun t i => trialScale (r i) (h i) (u i) t) (trialM M X U r h u)
    (fun _ => continuousAt_const.add (continuousAt_id.mul continuousAt_const))
    (fun i => (trialScale_deriv (r i) (h i) (u i) 0).continuousAt)
    (trialM_deriv M X U r h u).self_of_nhds.continuousAt ?_ ?_
    (trialM_zero M X U r h u) (trialM_pd M X U r h u hf.pd hX hU)
    (trialM_margin X U h u hf haff)
  · simp
  · simp [trialScale]

/-- The key contradiction. A minimizing state with at least one active
coordinate must have an active endpoint. -/
theorem not_interior [DecidableEq ι] [Nonempty ι] (hp : 2 ≤ p)
    (hf : Feas A K x r M) (hb : IsBest A K x r M) (hint : ∀ i, |x i| < 1) :
    False := by
  choose X U hX hU hQX hQU heq hbound haff using
    fun i => (A i).slopes (x i) (r i) (hf.cube i) (hf.pos i)
  obtain ⟨h, u, ht, hd, he⟩ :=
    select_direction hp hf X U hX hU hQX hQU heq hbound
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
  have hm := combined_curvature p hp C N V W hpd (trialV_herm X U r h u hX hU)
    hder hacc U m g rfl
  have hd' : 0 < ∑ i, (1 + totL p C (N 0) g (U i)) * m i := by
    unfold g
    rw [h0]
    exact hd
  obtain ⟨ddF, ddf, hddF, hddf, hneg⟩ := hm hd' (by
    unfold g
    rw [h0, hvel]
    exact he)
  have hloc := trial_local_min hf hb hint X U h u hX hU haff
  have hfd (i : ι) := moment_deriv_eventually p (C i) N V hpd hder
  have hFd := moment_deriv_eventually 1 1 N V hpd hder
  refine barrier_descent x r h u f df ddf F ddF hf.cube hf.pos ?_ ?_
    (fun i => (hfd i).self_of_nhds) hddf
    (fun i => (hfd i).mono fun _ h' => h'.differentiableAt)
    (hFd.mono fun _ h' => h'.differentiableAt) hddF hneg hloc
  · intro i
    unfold f
    rw [h0]
    exact hf.slack i
  · intro i
    unfold df
    rw [h0, hvel]
    exact ht i

theorem endpoint : Endpoint := by
  intro ι δ _ _ _ _ _ p hp B A K x r M hf
  obtain ⟨y, s, N, hy, hb⟩ := exists_best hf
  refine ⟨y, s, N, hy, ?_⟩
  by_contra! h
  apply not_interior hp hy hb
  intro i
  exact lt_of_le_of_ne (hy.cube i) fun e => by
    rcases le_total 0 (y i) with hpos | hneg
    · rw [abs_of_nonneg hpos] at e
      exact (h i).1 e
    · rw [abs_of_nonpos hneg] at e
      exact (h i).2 (by linarith)

theorem signing : SigningBound :=
  signing_of_normalized (normalized_of_endpoint endpoint)

/-- The discrepancy theorem, with both norms written as norms of continuous
linear operators on Euclidean space. There are no algorithmic hypotheses. -/
theorem signing_operatorNorm (n d r : ℕ) (hr : 1 ≤ r)
    (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i, (A i).IsHermitian) (hrk : ∀ i, (A i).rank ≤ r)
    (z : Fin n → ℝ) (hz : ∀ i, |z i| ≤ 1) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ‖Matrix.toEuclideanLin (∑ i, (s i - z i) • A i) |>.toContinuousLinearMap‖ ≤
        32 * Real.sqrt ((max 2 (Nat.clog 2 (2*r)) : ℕ) : ℝ) *
          Real.sqrt ‖Matrix.toEuclideanLin (∑ i, A i ^ 2) |>.toContinuousLinearMap‖ := by
  exact signing n d r hr A hA hrk z hz

end
end MatrixDiscrepancy

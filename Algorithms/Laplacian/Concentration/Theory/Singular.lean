import Algorithms.Laplacian.Elimination.Theory.LogarithmicSplit

/-! Concentration without a spectral gap. Compare the same random elimination
to each strictly positive regularization of its energy. The finite recursion
lets us remove the regularizer without any uniform lower eigenvalue bound. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
open Finset Matrix GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor MGF
open Filter Topology
noncomputable section
variable {n m r k : ℕ} (G : Graph n m) {ε s δ : ℝ}

/-- Eliminate the original vertices. The extra vertex has no incident copies. -/
def lapStart (r : ℕ) (hr : 0 < r) : Store (n+1) :=
  setupNonneg G 0 (fun _ => le_rfl) r hr

def Spectral (ε : ℝ) (z : Store (n+1)) : Prop :=
  ∀ x, let y := MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) x
       |diagEnergy (fun i => z.diag i.succ) x - G.energy y| ≤ ε * G.energy y

private def relaxed (ε δ : ℝ) (z : Store (n+1)) : Prop :=
  ∀ x, let y := MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) x
       |diagEnergy (fun i => z.diag i.succ) x - G.energy y| ≤
         ε * (δ * (∑ i, y i ^ 2) + G.energy y)

private theorem law_eventually {N : ℕ} (R : Rule N)
    (f : ℝ → Store N → ℝ) (g : Store N → ℝ)
    (h : ∀ z, ∀ᶠ t in 𝓝[>] (0:ℝ), f t z = g z)
    (V : Finset (Fin N)) (a : Store N) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), R.law V a (f t) = R.law V a g := by
  induction V using Finset.strongInductionOn generalizing a with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with rfl|ne
    · simpa only [R.empty] using h a
    have H : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ R.pivots V a, ∀ u : Tape (degree a.edges i),
        R.law (V.erase i) (a.step i u) (f t) = R.law (V.erase i) (a.step i u) g :=
      eventually_all.mpr fun i => eventually_all.mpr fun hi => eventually_all.mpr fun u =>
        ih _ (erase_ssubset (R.subset V a hi)) _
    filter_upwards [H] with t eq
    rw [R.step ne,R.step ne]
    congr 1
    exact sum_congr rfl fun i hi => sum_congr rfl fun u _ => by rw [eq i hi u]

private theorem relaxed_eventually (he : 0 < ε) (z : Store (n+1)) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), failureIndicator (relaxed G ε δ z) = failureIndicator (Spectral G ε z) := by
  by_cases ok : Spectral G ε z
  · filter_upwards [self_mem_nhdsWithin] with δ (hd : 0 < δ)
    have h : relaxed G ε δ z := by
      intro x
      exact (ok x).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (mul_nonneg hd.le (sum_nonneg fun _ _ => sq_nonneg _))) he.le)
    simp [failureIndicator,h,ok]
  have bad := ok
  unfold Spectral at bad
  dsimp only at bad
  push Not at bad
  obtain ⟨x,hx⟩ := bad
  let y := MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) x
  have lim : Tendsto (fun δ : ℝ => ε * (δ * (∑ i, y i ^ 2) + G.energy y))
      (𝓝[>] 0) (𝓝 (ε * G.energy y)) := by
    simpa using (((continuousWithinAt_id (x := (0:ℝ)) (s := Set.Ioi 0)).tendsto.mul_const
      (∑ i, y i ^ 2)).add_const (G.energy y)).const_mul ε
  filter_upwards [lim.eventually (eventually_lt_nhds hx)] with δ h
  have no : ¬relaxed G ε δ z := fun a => not_le_of_gt h (a x)
  simp [failureIndicator,no,ok]

private theorem dominates (hd : 0 < δ) (x : Vec (n+1)) :
    (grounded G 0 (fun _ => le_rfl)).energy x ≤
      (grounded G (fun _ => δ) (fun _ => hd.le)).energy x := by
  rw [Graph.energy_eq,Graph.energy_eq]
  refine sum_le_sum fun i _ => ?_
  cases i using Fin.addCases
  · simp [grounded]
  simp [grounded]
  exact mul_nonneg hd.le (sq_nonneg _)

private theorem charge_error {A : Mat n} (sym : A.IsHermitian) (hs : 1 ≤ s)
    (v : Vec n) (bad : ε * (v ⬝ᵥ v) < |quad A v|) :
    Real.exp (s * ε) ≤ barrier s A := by
  have pos : 0 < s := by linarith
  unfold barrier
  rcases lt_abs.mp bad with h|h
  · refine (detects (sym_smul sym s) v ?_).trans (le_add_of_nonneg_right (nonneg _))
    rw [quad_smul,mul_assoc]
    exact mul_lt_mul_of_pos_left h pos
  refine (detects (sym_smul sym (-s)) v ?_).trans (le_add_of_nonneg_left (nonneg _))
  rw [quad_smul,mul_assoc,neg_mul,← mul_neg]
  exact mul_lt_mul_of_pos_left h pos

private theorem relaxed_tail (R : Rule (n+1)) (hd : 0 < δ) (he : ε ≤ 1/2) (hr : 0 < r)
    (hs : 1 ≤ s) (large : 16*s^2 ≤ r) :
    R.law (active n) (lapStart G r hr)
      (fun z => failureIndicator (relaxed G ε δ z)) ≤
        (2*n : ℝ) * Real.exp (R.rate * harmonic n - s * ε) := by
  let A := grounded G 0 (fun _ => le_rfl)
  let H := grounded G (fun _ => δ) (fun _ => hd.le)
  obtain ⟨U,norm,span⟩ := coordinates G (fun _ => δ) (fun _ => hd)
  let f := fun z : Store (n+1) => failureIndicator (relaxed G ε δ z)
  have valid := start (split A r hr)
  rw [split_lap] at valid
  have sym : (comp U 0).IsHermitian := by rw [comp_zero]; exact isHermitian_zero
  have light : Bounded H r (split A r hr) :=
    fun e h x => (split_bounded A r hr e h x).trans (dominates G hd x)
  have env : Envelope U (initial (split A r hr)) 0 := by
    intro v
    change (graph (split A r hr)).energy (combine U v) ≤ _
    rw [show (graph (split A r hr)).energy (combine U v) = A.energy (combine U v) by
      simp [Graph.energy,split_lap]]
    refine (dominates G hd _).trans ?_
    rw [norm,comp_zero]
    simp [quad,dotProduct,sq]
  have bound : R.law (active n) (lapStart G r hr)
      (fun z => Real.exp (s*ε) * f z) ≤ R.budget (active n).card * barrier s (comp U 0) := by
    apply R.stopped_bound norm light hr hs large valid (fun _ _ => rfl) env sym
    · intro z
      refine (mul_le_of_le_one_right (Real.exp_pos _).le
        (show f z ≤ 1 by unfold f failureIndicator; split <;> norm_num)).trans ?_
      rw [Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ s by linarith)]
    intro z o D tr mem herm _
    by_cases ok : relaxed G ε δ z
    · simpa [f,failureIndicator,ok] using barrier_nn s (comp U D)
    rw [show f z = 1 by simp [f,failureIndicator,ok],mul_one]
    unfold relaxed at ok
    dsimp only at ok
    push Not at ok
    obtain ⟨x,bad⟩ := ok
    let y := MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap project)) x
    obtain ⟨v,eq⟩ := span y
    apply charge_error herm hs v
    have normeq : v ⬝ᵥ v = δ * (∑ i, y i ^ 2) + G.energy y := by
      have t := norm v
      rw [eq,grounded_energy] at t
      simpa [dotProduct,sq,diagEnergy,mul_sum] using t.symm
    have h : Valid A.lap o z D := by simpa using tr
    have energy := (h.projected G 0 (fun _ => le_rfl) mem).2.1 x
    have diff : quad (restrict D) y = diagEnergy (fun i => z.diag i.succ) x - G.energy y := by
      rw [← energy]
      change _ = quad (system G 0 + restrict D) y - G.energy y
      simp [quad,system,add_mulVec,dotProduct_add,Graph.energy]
    rw [comp_quad,eq,← restrict_energy,diff,normeq]
    exact bad
  rw [R.scale,active_card,comp_zero,barrier,smul_zero,smul_zero,phi_zero] at bound
  rw [Real.exp_sub,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
  unfold Rule.budget f at bound
  linarith only [bound]

theorem rule_spectral_tail (R : Rule (n+1)) (he : 0 < ε) (half : ε ≤ 1/2) (hr : 0 < r)
    (hs : 1 ≤ s) (large : 16*s^2 ≤ r) :
    R.law (active n) (lapStart G r hr) (fun z => failureIndicator (Spectral G ε z)) ≤
      (2*n : ℝ) * Real.exp (R.rate * harmonic n - s * ε) := by
  have eq := law_eventually R (fun δ z => failureIndicator (relaxed G ε δ z))
    (fun z => failureIndicator (Spectral G ε z)) (relaxed_eventually G he)
    (active n) (lapStart G r hr)
  obtain ⟨δ,hd,e⟩ := (eventually_and.mpr
    ⟨show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin,eq⟩).exists
  rw [← e]
  exact relaxed_tail G R hd half hr hs large

theorem lap_spectral_tail (he : 0 < ε) (half : ε ≤ 1/2) (hr : 0 < r)
    (hs : 1 ≤ s) (large : 16*s^2 ≤ r) :
    Elim.run (active n) (lapStart G r hr) (fun z => failureIndicator (Spectral G ε z)) ≤
      (2*n : ℝ) * Real.exp (3 * harmonic n - s * ε) := by
  exact rule_spectral_tail G (uniform _) he half hr hs large

/-- An inverse-square dependence on the requested factor tolerance. -/
theorem lap_spectral (he : 0 < ε) (half : ε ≤ 1/2)
    (hr : 0 < r) (hk : 0 < k) (copies : 16 * (4 * (levels n k : ℝ) / ε)^2 ≤ r) :
    Elim.run (active n) (lapStart G r hr) (fun z => failureIndicator (Spectral G ε z)) ≤
      1 / (k:ℝ) := by
  have one : (1:ℝ) ≤ levels n k := by exact_mod_cast levels_pos n k
  have hs : 1 ≤ 4 * (levels n k : ℝ) / ε := (le_div_iff₀ he).mpr (by linarith)
  refine (lap_spectral_tail G he half hr hs copies).trans ?_
  rw [div_mul_cancel₀ _ he.ne']
  convert tail_le n hk using 1
  unfold tailBound
  ring_nf

end
end GraphAlgorithms.Elim

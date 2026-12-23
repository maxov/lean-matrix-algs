import Applications.Cut.Nonuniform.Relaxation.Theory.Approximate

/-!
# The rational and real optima agree

For each strictly larger target, perturb a real feasible matrix within the
remaining budget. The perturbation only increases the demand, so exact
normalization can only improve the objective.
-/
namespace SC
open Finset
variable {V : Type} [Fintype V] [LinearOrder V] {C D : V → V → ℚ}

omit [Fintype V] [LinearOrder V] in
theorem positive_real_demand (hD : ∃ x y, x ≠ y ∧ 0 < D x y) :
    ∃ x y, x ≠ y ∧ 0 < realWeights D x y := by
  obtain ⟨x, y, hn, hp⟩ := hD
  exact ⟨x, y, hn, Rat.cast_pos.mpr hp⟩

theorem rational_near_optimal (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hD : ∃ x y, x ≠ y ∧ 0 < D x y) {B : ℝ}
    (hB : sdpValue (realWeights C) (realWeights D) < B) :
    ∃ R, Ready D R ∧ (gramCost C R : ℝ) < B := by
  have hr := realWeights_nonneg hc
  have hw' := realWeights_nonneg hw
  obtain ⟨S, hS⟩ := demand_cut hw' (positive_real_demand hD)
  have hne : (cost (realWeights C) '' {d | Feasible (realWeights D) d}).Nonempty :=
    ⟨_, _, normalized_cut_feasible _ S hS, rfl⟩
  obtain ⟨_, ⟨d, hd, rfl⟩, hb⟩ := exists_lt_of_csInf_lt hne hB
  obtain ⟨Q, hQ, rfl⟩ := (feasible_iff_gram _ _).mp hd
  let M := cost (realWeights C) (fun _ _ => 1)
  have hm : 0 ≤ M := cost_nonneg hr (fun _ _ => zero_le_one)
  let e := (B - cost (realWeights C) (gramMetric Q)) / (M+1)
  have he : 0 < e := div_pos (sub_pos.mpr hb) (by positivity)
  obtain ⟨P, hs, hp, ht, herr⟩ := rational_perturb hQ he
  have hn : 1 ≤ cost (realWeights D) (gramDist P) :=
    hd.2.1 ▸ (perturb_cost hw' herr).1
  refine ⟨_, normalizeGram_ready D P hs hp ht (zero_lt_one.trans_le hn), ?_⟩
  rw [gramCost_cast, normalizeGram_dist, cost_div]
  have hnn := cost_nonneg hr (fun x y => (hd.1.nonneg x y).trans (herr x y).1)
  have heq : e * (M+1) = B - cost (realWeights C) (gramMetric Q) :=
    div_mul_cancel₀ _ (by positivity)
  apply lt_of_le_of_lt (div_le_self hnn hn)
  apply lt_of_le_of_lt (perturb_cost hr herr).2
  change cost (realWeights C) (gramMetric Q) + M * e < B
  linarith only [he, heq]

/-- Exact equality of infima. The right side ranges only over normalized
rational matrices and uses a rational objective before its final cast. -/
theorem rational_infimum (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hD : ∃ x y, x ≠ y ∧ 0 < D x y) :
    sdpValue (realWeights C) (realWeights D) =
      sInf ((fun Q => (gramCost C Q : ℝ)) '' {Q | Ready D Q}) := by
  let s := sdpValue (realWeights C) (realWeights D)
  let A := (fun Q => (gramCost C Q : ℝ)) '' {Q | Ready D Q}
  have hlow : ∀ a ∈ A, s ≤ a := by
    rintro _ ⟨Q, hQ, rfl⟩
    change s ≤ (gramCost C Q : ℝ)
    rw [gramCost_cast]
    exact sdpValue_le (realWeights_nonneg hc) (Ready.feasible hQ)
  have approx : ∀ b, s < b → ∃ a ∈ A, a < b := by
    intro b hb
    obtain ⟨P, hp, hlt⟩ := rational_near_optimal hc hw hD hb
    exact ⟨_, ⟨P, hp, rfl⟩, hlt⟩
  obtain ⟨a, ha, -⟩ := approx (s+1) (lt_add_one _)
  refine le_antisymm (le_csInf ⟨a,ha⟩ hlow) (le_of_not_gt fun h => ?_)
  obtain ⟨b, hb, hlt⟩ := approx (sInf A) h
  exact hlt.not_ge (csInf_le ⟨s, hlow⟩ hb)

end SC

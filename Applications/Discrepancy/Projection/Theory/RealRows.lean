import Applications.Discrepancy.Projection.Theory.Rows

/-!
# Rational projected columns in real coordinates

The constraints, diagonal weights and quadratic form may be stated over the
reals. Rational lifts of their entries suffice to use the rational projector.
-/

namespace MatrixDiscrepancy.RationalProjector
open Matrix

variable {ι κ : Type}

private theorem rational_matrix (J : Matrix ι κ ℝ)
    (hJ : ∀ i j, ∃ q : ℚ, (q : ℝ) = J i j) :
    ∃ A : Matrix ι κ ℚ, A.map (Rat.castHom ℝ) = J := by
  choose a ha using hJ
  exact ⟨Matrix.of a, Matrix.ext ha⟩

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A rational lift, an independent spanning selection of its rows and the
column index witness exactly how the normalized vector was obtained. -/
def ProjectedDirection (J : Matrix ι κ ℝ) (d u : κ → ℝ) : Prop :=
  ∃ (A : Matrix ι κ ℚ) (b : κ → ℚ) (s : Finset ι) (i : κ),
    A.map (Rat.castHom ℝ) = J ∧ (∀ j, (b j : ℝ) = d j) ∧
    LinearIndependent ℚ (restrictRows A s).row ∧
    Submodule.span ℚ (Set.range (restrictRows A s).row) =
      Submodule.span ℚ (Set.range A.row) ∧
    let v := (proj (restrictRows A s) b).col i
    v ≠ 0 ∧ ∀ j, (normalize v j : ℝ) = u j

/-- Transfer the rational column and all of its guarantees to real arithmetic. -/
theorem real_direction (J : Matrix ι κ ℝ) (d : κ → ℝ)
    (hJ : ∀ i j, ∃ q : ℚ, (q : ℝ) = J i j)
    (hD : ∀ i, ∃ q : ℚ, (q : ℝ) = d i)
    (hd : ∀ i, 0 < d i) (N : ℕ) (hn : 0 < N)
    (hrow : Fintype.card ι ≤ N) (hcol : Fintype.card κ = 2 * N)
    (E : Matrix κ κ ℝ) (hR : ∀ i j, ∃ q : ℚ, (q : ℝ) = E i j)
    (hE : E.PosSemidef) (hdiag : ∀ i, E i i ≤ d i / 64) :
    ∃ u : κ → ℝ, ProjectedDirection J d u ∧
      (∀ i, ∃ q : ℚ, (q : ℝ) = u i) ∧
      (∀ i, |u i| ≤ 1) ∧ (∃ i, |u i| = 1) ∧ J *ᵥ u = 0 ∧
      0 < ∑ i, d i * u i ^ 2 ∧ u ⬝ᵥ (E *ᵥ u) ≤ (∑ i, d i * u i ^ 2) / 32 := by
  obtain ⟨A, rfl⟩ := rational_matrix J hJ
  obtain ⟨R, rfl⟩ := rational_matrix E hR
  choose b hb using hD
  have hb' : (fun i => (b i : ℝ)) = d := funext hb
  subst d
  have hpos (i : κ) : 0 < b i := Rat.cast_pos.mp (hd i)
  have hbound (i : κ) : R i i ≤ b i / 64 := by
    have hi : (R i i : ℝ) ≤ (b i : ℝ) / 64 := hdiag i
    exact_mod_cast hi
  obtain ⟨s, hi, hsp, i, hv, -, -, -, ha, ⟨j, he⟩, hk, hp, hc⟩ :=
    rational_direction A b hpos N hn hrow hcol R hE hbound
  let w := normalize ((proj (restrictRows A s) b).col i)
  refine ⟨fun k => (w k : ℝ), ⟨A, b, s, i, rfl, hb, hi, hsp, hv, fun _ => rfl⟩,
    fun k => ⟨w k, rfl⟩, ?_, ⟨j, ?_⟩, ?_, ?_, ?_⟩
  · intro k
    change |(w k : ℝ)| ≤ 1
    exact_mod_cast (show |w k| ≤ 1 from ha k)
  · change |(w j : ℝ)| = 1
    exact_mod_cast (show |w j| = 1 from he)
  · funext k
    have hz : ((A *ᵥ w) k : ℝ) = 0 := by rw [show A *ᵥ w = 0 from hk, Pi.zero_apply, Rat.cast_zero]
    simpa only [mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum,
      Rat.cast_mul, Pi.zero_apply] using! hz
  · have h : 0 < (weight b w : ℝ) := Rat.cast_pos.mpr hp
    simpa only [weight, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow] using h
  · have h : ((w ⬝ᵥ (R *ᵥ w) : ℚ) : ℝ) ≤ (weight b w : ℝ) / 32 := by
      exact_mod_cast (show w ⬝ᵥ (R *ᵥ w) ≤ weight b w / 32 from hc)
    simpa only [weight, mulVec, dotProduct, Matrix.map_apply,
      Rat.cast_sum, Rat.cast_mul, Rat.cast_pow] using! h

end MatrixDiscrepancy.RationalProjector

import Applications.Discrepancy.Projection.Theory

/-!
# Rational directions for dependent constraint rows

Selecting independent rows with the same span preserves the entire kernel,
including the case of an empty selection. A maximum absolute entry of each
nonzero projected column determines a rational normalization.
-/
namespace MatrixDiscrepancy.RationalProjector
open Matrix

variable {ι κ : Type}
variable (J : Matrix ι κ ℚ) (d : κ → ℚ)

def restrictRows (s : Finset ι) : Matrix s κ ℚ :=
  J.submatrix (fun i : s => (i : ι)) id

theorem exists_row_basis [Fintype ι] :
    ∃ s : Finset ι, LinearIndependent ℚ (restrictRows J s).row ∧
      Submodule.span ℚ (Set.range (restrictRows J s).row) =
        Submodule.span ℚ (Set.range J.row) := by
  classical
  have h : LinearIndepOn ℚ J.row ∅ := by simp
  obtain ⟨b, -, -, hsp, hi⟩ := exists_linearIndepOn_extension h (Set.empty_subset Set.univ)
  obtain ⟨s, rfl⟩ : ∃ s : Finset ι, (s : Set ι) = b := ⟨b.toFinset, Set.coe_toFinset b⟩
  refine ⟨s, hi, ?_⟩
  change Submodule.span ℚ (Set.range ((s : Set ι).domRestrict J.row)) = _
  rw [Set.range_domRestrict]
  rw [Set.image_univ] at hsp
  exact le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
    (Submodule.span_le.mpr hsp)

variable [Fintype κ]

theorem kernel_iff (s : Finset ι)
    (hsp : Submodule.span ℚ (Set.range (restrictRows J s).row) =
      Submodule.span ℚ (Set.range J.row)) (v : κ → ℚ) :
    restrictRows J s *ᵥ v = 0 ↔ J *ᵥ v = 0 := by
  constructor
  · intro hv
    have aux : ∀ w ∈ Submodule.span ℚ (Set.range (restrictRows J s).row), w ⬝ᵥ v = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨i,rfl⟩ := ha
        exact congrFun hv i
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [add_dotProduct, h₁, h₂, add_zero]
      | smul _ _ _ ih => rw [smul_dotProduct, ih, smul_zero]
    rw [hsp] at aux
    exact funext fun i => aux (J.row i) (Submodule.subset_span ⟨i,rfl⟩)
  · exact fun hv => funext fun i => congrFun hv i.val

/-- Maximum coordinate magnitude, also defined on the empty index type. -/
def maxAbs (v : κ → ℚ) : ℚ :=
  (insert 0 (Finset.univ.image fun i => |v i|)).max' (Finset.insert_nonempty _ _)

def normalize (v : κ → ℚ) : κ → ℚ := (maxAbs v)⁻¹ • v

theorem abs_le_maxAbs (v : κ → ℚ) (i : κ) : |v i| ≤ maxAbs v :=
  Finset.le_max' (insert 0 (Finset.univ.image fun i => |v i|)) (|v i|)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun j => |v j|) (Finset.mem_univ i)))

theorem maxAbs_pos (v : κ → ℚ) (hv : v ≠ 0) : 0 < maxAbs v := by
  by_contra! he
  exact hv (funext fun i => abs_nonpos_iff.mp ((abs_le_maxAbs v i).trans he))

theorem normalize_bounds (v : κ → ℚ) (hv : v ≠ 0) :
    (∀ j, |normalize v j| ≤ 1) ∧ ∃ j, |normalize v j| = 1 := by
  have hp := maxAbs_pos v hv
  have he (i : κ) : |normalize v i| = (maxAbs v)⁻¹ * |v i| := by
    rw [normalize, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  constructor
  · intro i
    rw [he]
    exact (mul_le_mul_of_nonneg_left (abs_le_maxAbs v i) (inv_pos.mpr hp).le).trans_eq
      (inv_mul_cancel₀ hp.ne')
  · have hm : maxAbs v ∈ insert 0 (Finset.univ.image fun i => |v i|) := Finset.max'_mem _ _
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hm).resolve_left hp.ne')
    exact ⟨i, by rw [he, hi, inv_mul_cancel₀ hp.ne']⟩

theorem weight_smul (c : ℚ) (v : κ → ℚ) : weight d (c • v) = c^2 * weight d v := by
  unfold weight
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul]
  ring

theorem normalize_cost (E : Matrix κ κ ℚ) (v : κ → ℚ) (hv : v ≠ 0)
    (hker : J *ᵥ v = 0) (hpos : 0 < weight d v)
    (hcost : v ⬝ᵥ (E *ᵥ v) ≤ weight d v / 32) :
    J *ᵥ normalize v = 0 ∧ 0 < weight d (normalize v) ∧
    normalize v ⬝ᵥ (E *ᵥ normalize v) ≤ weight d (normalize v) / 32 := by
  unfold normalize
  refine ⟨by rw [mulVec_smul, hker, smul_zero], ?_, ?_⟩
  · rw [weight_smul]
    exact mul_pos (pow_pos (inv_pos.mpr (maxAbs_pos v hv)) 2) hpos
  · rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, ← sq, weight_smul, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hcost (sq_nonneg _)

variable [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- Any basis of the constraint rows works. Only the columns of its projector
need to be considered, even when the original rows are dependent. -/
theorem rational_cost_column_of_basis (s : Finset ι)
    (hi : LinearIndependent ℚ (restrictRows J s).row)
    (hsp : Submodule.span ℚ (Set.range (restrictRows J s).row) =
      Submodule.span ℚ (Set.range J.row))
    (hd : ∀ i, 0 < d i) (N : ℕ) (hn : 0 < N)
    (hrow : Fintype.card ι ≤ N) (hcol : Fintype.card κ = 2 * N)
    (E : Matrix κ κ ℚ) (hE : (E.map (Rat.castHom ℝ)).PosSemidef)
    (hdiag : ∀ i, E i i ≤ d i / 64) :
    ∃ i : κ, let v := (proj (restrictRows J s) d).col i
             v ≠ 0 ∧ J *ᵥ v = 0 ∧ 0 < weight d v ∧
             v ⬝ᵥ (E *ᵥ v) ≤ weight d v / 32 := by
  have hs : Fintype.card s ≤ N :=
    (Fintype.card_le_of_injective (fun i : s => (i : ι)) Subtype.val_injective).trans hrow
  obtain ⟨i, hv, hk, hp, hc⟩ :=
    rational_cost_column (restrictRows J s) d hi hd N hn hs hcol E hE hdiag
  exact ⟨i, hv, (kernel_iff J s hsp _).mp hk, hp, hc⟩

/-- An unscaled column and its rational unit infinity-norm rescaling obey the
same full set of constraints and the same quadratic cost estimate. -/
theorem rational_direction (hd : ∀ i, 0 < d i) (N : ℕ) (hn : 0 < N)
    (hrow : Fintype.card ι ≤ N) (hcol : Fintype.card κ = 2 * N)
    (E : Matrix κ κ ℚ) (hE : (E.map (Rat.castHom ℝ)).PosSemidef)
    (hdiag : ∀ i, E i i ≤ d i / 64) :
    ∃ s : Finset ι, LinearIndependent ℚ (restrictRows J s).row ∧
      Submodule.span ℚ (Set.range (restrictRows J s).row) =
        Submodule.span ℚ (Set.range J.row) ∧
      ∃ i : κ, let v := (proj (restrictRows J s) d).col i
               let u := normalize v
               v ≠ 0 ∧ J *ᵥ v = 0 ∧ 0 < weight d v ∧
               v ⬝ᵥ (E *ᵥ v) ≤ weight d v / 32 ∧
               (∀ j, |u j| ≤ 1) ∧ (∃ j, |u j| = 1) ∧
               J *ᵥ u = 0 ∧ 0 < weight d u ∧ u ⬝ᵥ (E *ᵥ u) ≤ weight d u / 32 := by
  obtain ⟨s, hi, hsp⟩ := exists_row_basis J
  obtain ⟨i, hv, hk, hp, hc⟩ :=
    rational_cost_column_of_basis J d s hi hsp hd N hn hrow hcol E hE hdiag
  obtain ⟨hb, he⟩ := normalize_bounds _ hv
  exact ⟨s, hi, hsp, i, hv, hk, hp, hc, hb, he, normalize_cost J d E _ hv hk hp hc⟩

end MatrixDiscrepancy.RationalProjector

import Applications.Discrepancy.Curvature.Theory.Direction
import Applications.Discrepancy.Projection.Theory.OrderedScan

/-!
# Rational descent directions

Only the entries of the constraint matrix, diagonal weights and quadratic
cost need rational witnesses. The matrix data and positive functional may
otherwise be arbitrary. The weighted result keeps the projected column
certificate for the first successful test in the specified order.
-/

namespace MatrixDiscrepancy
open Matrix
open scoped ComplexOrder MatrixOrder

/-- A rational scalar represented in the reals. -/
def RQ (x : ℝ) : Prop := ∃ q : ℚ, (q : ℝ) = x

variable {ι κ δ : Type} [Fintype ι] [Fintype κ] [Fintype δ]

/-- Symmetrize the quadratic cost because the real-linear functional is
unconstrained on skew-Hermitian inputs. -/
noncomputable def directionCost (B : κ → Matrix δ δ ℂ) (Z : Matrix δ δ ℂ)
    (L : Matrix δ δ ℂ →ₗ[ℝ] ℝ) (p : ℕ) : Matrix κ κ ℝ :=
  let E : Matrix κ κ ℝ := Matrix.of fun i j => (p:ℝ) * L (B i * Z * B j)
  (1/2:ℝ) • (E + Eᵀ)

private theorem rational_matrix_of_cost (B : κ → Matrix δ δ ℂ) (Z : Matrix δ δ ℂ)
    (L : Matrix δ δ ℂ →ₗ[ℝ] ℝ) (p : ℕ)
    (hB : ∀ i, (B i).IsHermitian) (hZ : Z.PosSemidef)
    (hL : ∀ A : Matrix δ δ ℂ, A.PosSemidef → 0 ≤ L A)
    (heq : ∀ i j, RQ (L (B i * Z * B j))) :
    let R := directionCost B Z L p
    R.PosSemidef ∧ (∀ i j, RQ (R i j)) ∧ (∀ i, R i i = (p:ℝ) * L (B i * Z * B i)) ∧
      ∀ y : κ → ℝ, y ⬝ᵥ (R *ᵥ y) =
        (p:ℝ) * L ((∑ i, y i • B i) * Z * (∑ j, y j • B j)) := by
  let E : Matrix κ κ ℝ := Matrix.of fun i j => (p:ℝ) * L (B i * Z * B j)
  intro R
  have hR : R = (1/2:ℝ) • (E + Eᵀ) := rfl
  have eq (y : κ → ℝ) : y ⬝ᵥ (R *ᵥ y) =
      (p:ℝ) * L ((∑ i, y i • B i) * Z * (∑ j, y j • B j)) := by
    have symm : y ⬝ᵥ (R *ᵥ y) = y ⬝ᵥ (E *ᵥ y) := by
      rw [hR]
      rw [Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
        Matrix.mulVec_transpose, dotProduct_comm y (y ᵥ* E), ← Matrix.dotProduct_mulVec,
        smul_eq_mul]
      ring
    rw [symm, Matrix.sum_mul, Matrix.sum_mul, map_sum, Finset.mul_sum]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mulVec, dotProduct, map_sum,
      Finset.mul_sum, E, Matrix.of_apply, Matrix.smul_mul, Matrix.mul_smul, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.ext ?_) ?_, ?_, ?_, eq⟩
  · intro i j
    simp only [hR, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, star_trivial,
      add_comm (E j i)]
  · intro y
    rw [star_trivial, eq]
    have hv : (∑ i, y i • B i)ᴴ = ∑ i, y i • B i := by
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.conjTranspose_smul, star_trivial, (hB i).eq]
    have hz := hZ.conjTranspose_mul_mul_same (∑ i, y i • B i)
    rw [hv] at hz
    exact mul_nonneg (Nat.cast_nonneg _) (hL _ hz)
  · intro i j
    obtain ⟨a, ha⟩ := heq i j
    obtain ⟨b, hb⟩ := heq j i
    refine ⟨(1/2 : ℚ) * (p * a + p * b), ?_⟩
    simp [hR, E, smul_eq_mul, ha, hb, mul_add]
  · intro i
    simp only [hR, E, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.of_apply, smul_eq_mul]
    ring

/-- A rational weighted direction with its actual projected-column witness. -/
theorem rational_weighted_direction [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    (e : Fin (Fintype.card ι) ≃ ι) (f : Fin (Fintype.card κ) ≃ κ)
    (B : κ → Matrix δ δ ℂ)
    (Z : Matrix δ δ ℂ) (L : Matrix δ δ ℂ →ₗ[ℝ] ℝ) (p : ℕ) (d : κ → ℝ)
    (J : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hcard : Fintype.card κ = 2 * Fintype.card ι)
    (hB : ∀ i, (B i).IsHermitian) (hZ : Z.PosSemidef)
    (hL : ∀ A : Matrix δ δ ℂ, A.PosSemidef → 0 ≤ L A)
    (hd : ∀ i, 0 < d i) (hc : ∀ i, (p:ℝ) * L (B i * Z * B i) ≤ d i / 64)
    (hdq : ∀ i, RQ (d i))
    (heq : ∀ i j, RQ (L (B i * Z * B j)))
    (hjq : ∀ y : κ → ℝ, (∀ i, RQ (y i)) → ∀ i, RQ (J y i)) :
    ∃ x : κ → ℝ, let V := ∑ i, x i • B i
                 let D := ∑ i, d i * (x i) ^ 2
                 RationalProjector.Scanned e f (LinearMap.toMatrix' J) d
                   (directionCost B Z L p) x ∧
                 (∀ i, RQ (x i)) ∧ (∀ i, |x i| ≤ 1) ∧ (∃ i, |x i| = 1) ∧
                 J x = 0 ∧ 0 < D ∧ (p:ℝ) * L (V * Z * V) ≤ D / 32 := by
  obtain ⟨hR, hr, hdiag, hcost⟩ := rational_matrix_of_cost B Z L p hB hZ hL heq
  have hj : ∀ i j, RQ (LinearMap.toMatrix' J i j) := by
    intro i j
    rw [LinearMap.toMatrix'_apply]
    apply hjq
    intro k
    rw [Pi.single_apply]
    split
    · exact ⟨1, Rat.cast_one⟩
    · exact ⟨0, Rat.cast_zero⟩
  obtain ⟨x, hcert, hx, hle, he, hker, hpos, hbound⟩ :=
    RationalProjector.real_scan e f (LinearMap.toMatrix' J) d hj hdq hd
      (Fintype.card ι) Fintype.card_pos le_rfl hcard (directionCost B Z L p) hr hR
      (fun i => (hdiag i).trans_le (hc i))
  rw [LinearMap.toMatrix'_mulVec] at hker
  rw [hcost] at hbound
  exact ⟨x, hcert, hx, hle, he, hker, hpos, hbound⟩

/-- A normalized projected column for the slack constraints in the two
sets of coordinates. The scan uses the given row and column orders. -/
def FromColumn [DecidableEq ι]
    (e : Fin (Fintype.card ι) ≃ ι) (f : Fin (Fintype.card (ι ⊕ ι)) ≃ (ι ⊕ ι))
    (p : ℕ) (Z : Matrix δ δ ℂ) (L : Matrix δ δ ℂ →ₗ[ℝ] ℝ) (X U : ι → Matrix δ δ ℂ)
    (ρ : ι → ℝ) (J : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] (ι → ℝ)) (h u : ι → ℝ) : Prop :=
  let d : ι ⊕ ι → ℝ := Sum.elim (fun i => (1 + L (U i)) * ρ i)
    (fun i => (1 + L (U i)) * (4 / ρ i))
  let split : ((ι ⊕ ι) → ℝ) →ₗ[ℝ] ((ι → ℝ) × (ι → ℝ)) :=
    { toFun := fun y => (fun i => y (.inl i), fun i => y (.inr i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ∃ y, RationalProjector.Scanned e f (LinearMap.toMatrix' (J.comp split)) d
      (directionCost (Sum.elim X U) Z L p) y ∧
    h = (fun i => y (.inl i)) ∧ u = (fun i => y (.inr i))

/-- The direction needed in the descent step, in the original coordinates.
The velocity h moves the signs and u moves the scales. There is one row of the
slack Jacobian J per active sign and two real variables per row. -/
theorem rational_good_direction [DecidableEq ι] [Nonempty ι]
    (e : Fin (Fintype.card ι) ≃ ι) (f : Fin (Fintype.card (ι ⊕ ι)) ≃ (ι ⊕ ι))
    (X U : ι → Matrix δ δ ℂ)
    (Z : Matrix δ δ ℂ) (L : Matrix δ δ ℂ →ₗ[ℝ] ℝ) (p : ℕ) (ρ : ι → ℝ)
    (J : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] (ι → ℝ))
    (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian)
    (hZ : Z.PosSemidef) (hL : ∀ A : Matrix δ δ ℂ, A.PosSemidef → 0 ≤ L A)
    (hρ : ∀ i, 0 < ρ i) (hq : ∀ i, 0 ≤ L (U i))
    (hx : ∀ i, (p:ℝ) * L (X i * Z * X i) ≤ ρ i / 64 * L (U i))
    (hu : ∀ i, (p:ℝ) * L (U i * Z * U i) ≤ (4 / ρ i) / 64 * L (U i))
    (hρq : ∀ i, RQ (ρ i)) (huq : ∀ i, RQ (L (U i)))
    (heq : ∀ i j : ι ⊕ ι, RQ (L (Sum.elim X U i * Z * Sum.elim X U j)))
    (hjq : ∀ h u : ι → ℝ, (∀ i, RQ (h i)) → (∀ i, RQ (u i)) → ∀ i, RQ (J (h,u) i)) :
    ∃ h u : ι → ℝ,
      let V := ∑ i, (h i • X i + u i • U i)
      let D := ∑ i, (1 + L (U i)) * (ρ i * (h i)^2 + 4 * (u i)^2 / ρ i)
      FromColumn e f p Z L X U ρ J h u ∧ (∀ i, RQ (h i) ∧ RQ (u i)) ∧ (∀ i, |h i| ≤ 1 ∧ |u i| ≤ 1) ∧
      (∃ i, |h i| = 1 ∨ |u i| = 1) ∧ J (h,u) = 0 ∧ 0 < D ∧ (p:ℝ) * L (V * Z * V) ≤ D / 32 := by
  let B : ι ⊕ ι → Matrix δ δ ℂ := Sum.elim X U
  let d : ι ⊕ ι → ℝ := Sum.elim (fun i => (1 + L (U i)) * ρ i)
    (fun i => (1 + L (U i)) * (4 / ρ i))
  let split : ((ι ⊕ ι) → ℝ) →ₗ[ℝ] ((ι → ℝ) × (ι → ℝ)) :=
    { toFun := fun y => (fun i => y (.inl i), fun i => y (.inr i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hcard : Fintype.card (ι ⊕ ι) = 2 * Fintype.card ι := by
    rw [Fintype.card_sum, two_mul]
  have hB : ∀ i, (B i).IsHermitian := by
    rintro (i | i)
    · exact hX i
    · exact hU i
  have hd : ∀ i, 0 < d i := by
    rintro (i | i)
    · exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (hq i)) (hρ i)
    · exact mul_pos (add_pos_of_pos_of_nonneg zero_lt_one (hq i)) (div_pos (by norm_num) (hρ i))
  have hc : ∀ i, (p:ℝ) * L (B i * Z * B i) ≤ d i / 64 := by
    rintro (i | i)
    · apply (hx i).trans
      change _ ≤ (1 + L (U i)) * ρ i / 64
      linarith only [hρ i]
    · apply (hu i).trans
      change _ ≤ (1 + L (U i)) * (4 / ρ i) / 64
      have ht : 0 < 4 / ρ i := div_pos (by norm_num) (hρ i)
      linarith only [ht]
  have hdq : ∀ i, RQ (d i) := by
    rintro (i | i)
    · obtain ⟨a, ha⟩ := huq i
      obtain ⟨b, hb⟩ := hρq i
      exact ⟨(1+a) * b, by simp [d, ha, hb]⟩
    · obtain ⟨a, ha⟩ := huq i
      obtain ⟨b, hb⟩ := hρq i
      exact ⟨(1+a) * (4/b), by simp [d, ha, hb]⟩
  have hsplit : ∀ y, (∀ i, RQ (y i)) → ∀ i, RQ ((J.comp split) y i) :=
    fun y hy => hjq _ _ (fun i => hy (.inl i)) (fun i => hy (.inr i))
  obtain ⟨y, hcert, hy, hle, hunit, hj, hp, he⟩ :=
    rational_weighted_direction e f B Z L p d (J.comp split) hcard hB hZ hL hd hc hdq heq hsplit
  let h := fun i => y (.inl i)
  let u := fun i => y (.inr i)
  have hv : (∑ i, (h i • X i + u i • U i)) = ∑ i, y i • B i := by
    rw [Finset.sum_add_distrib, Fintype.sum_sum_type]
    rfl
  have hw : (∑ i, (1 + L (U i)) * (ρ i * (h i)^2 + 4 * (u i)^2 / ρ i)) =
      ∑ i, d i * (y i)^2 := by
    rw [Fintype.sum_sum_type _ (α₁ := ι) (α₂ := ι), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [d, Sum.elim_inl, Sum.elim_inr, h, u]
    ring
  refine ⟨h, u, ⟨y,hcert,rfl,rfl⟩, fun i => ⟨hy (.inl i), hy (.inr i)⟩,
    fun i => ⟨hle (.inl i), hle (.inr i)⟩, ?_, hj, ?_, ?_⟩
  · obtain ⟨i | i, hui⟩ := hunit
    · exact ⟨i, Or.inl hui⟩
    · exact ⟨i, Or.inr hui⟩
  · rwa [hw]
  · rwa [hv, hw]

end MatrixDiscrepancy

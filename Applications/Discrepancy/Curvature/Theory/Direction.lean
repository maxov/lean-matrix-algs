import Applications.Discrepancy.Signing.Theory.Base
import Mathlib.LinearAlgebra.Trace

/-! # A direction in the kernel of all slack derivatives

Rescale each coordinate by the square root of its quadratic weight. Rank-nullity
controls the trace of the orthogonal projector onto the kernel. The sum of the
coordinate costs bounds the cost after compression, so at least one projected
column works. We then undo the scaling and recover both families of velocities.
-/

namespace MatrixDiscrepancy

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι κ δ : Type} [Fintype ι] [Fintype κ]
  [Fintype δ]

/-- Project the axes onto the kernel of the rescaled constraints. -/
private theorem kernel_projector [DecidableEq κ] (J : (κ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hcard : Fintype.card κ = 2 * Fintype.card ι) :
    ∃ P : Matrix κ κ ℝ, P.IsHermitian ∧ P * P = P ∧
      (Fintype.card ι : ℝ) ≤ P.trace ∧ ∀ i, J (fun j => P j i) = 0 := by
  let T := J.comp (WithLp.linearEquiv 2 ℝ (κ → ℝ)).toLinearMap
  let K : Submodule ℝ (EuclideanSpace ℝ κ) := LinearMap.ker T
  let Q : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ κ := K.starProjection.toLinearMap
  have hp : LinearMap.IsProj K Q :=
    ⟨K.starProjection_apply_mem, fun _ hx => Submodule.starProjection_eq_self_iff.mpr hx⟩
  let b := EuclideanSpace.basisFun κ ℝ
  let P := LinearMap.toMatrix b.toBasis b.toBasis Q
  have hentry (i j : κ) : P i j = b.repr (Q (b j)) i := by
    unfold P
    rw [LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis]
  refine ⟨P, IsHermitian.ext ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [star_trivial, hentry, hentry, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.repr_apply_apply, real_inner_comm]
    exact K.starProjection_isSymmetric (b i) (b j)
  · unfold P
    rw [← LinearMap.toMatrix_mul, show Q * Q = Q from hp.isIdempotentElem]
  · unfold P
    rw [← LinearMap.trace_eq_matrix_trace, hp.trace]
    have hrank := T.finrank_range_add_finrank_ker
    have hle := (LinearMap.range T).finrank_le
    rw [Module.finrank_pi] at hle
    change _ + Module.finrank ℝ K = Module.finrank ℝ (EuclideanSpace ℝ κ) at hrank
    rw [finrank_euclideanSpace] at hrank
    exact_mod_cast (show Fintype.card ι ≤ Module.finrank ℝ K by omega)
  · intro i
    have eq : (fun j => P j i) = (Q (b i)).ofLp := by
      funext j
      rw [hentry]
      exact EuclideanSpace.basisFun_repr _ _ _ _
    rw [eq]
    exact hp.map_mem (b i)

/-- The projected-column bound with explicit constraint equations. -/
private theorem kernel_column [DecidableEq κ] [Nonempty ι] (J : (κ → ℝ) →ₗ[ℝ] (ι → ℝ))
    (hcard : Fintype.card κ = 2 * Fintype.card ι) (R : Matrix κ κ ℝ)
    (hR : R.PosSemidef) (hdiag : ∀ i, R i i ≤ 1 / 64) :
    ∃ y : κ → ℝ, J y = 0 ∧ 0 < ∑ i, (y i)^2 ∧
      y ⬝ᵥ (R *ᵥ y) ≤ (∑ i, (y i)^2) / 32 := by
  obtain ⟨P, hp, hpp, htr, hJ⟩ := kernel_projector J hcard
  have hpos : 0 < P.trace := lt_of_lt_of_le (by exact_mod_cast Fintype.card_pos) htr
  have ht : R.trace ≤ P.trace / 32 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hdiag i)
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at h
    push_cast at h
    change (∑ i, R i i) ≤ _
    linarith
  obtain ⟨i, hi, hc⟩ := projected_column hR hp hpp hpos ht
  have he (j : κ) : P i j = P j i := by simpa using hp.apply j i
  have heq : (∑ j, (P j i)^2) = P i i := by
    have h := congrArg (fun A : Matrix κ κ ℝ => A i i) hpp
    change (P * P) i i = P i i at h
    rw [Matrix.mul_apply] at h
    simpa only [he, sq] using h
  refine ⟨fun j => P j i, hJ i, heq.symm ▸ hi, ?_⟩
  rw [heq]
  rw [Matrix.mul_assoc, Matrix.mul_apply] at hc
  simpa only [he, Matrix.mul_apply, dotProduct, Matrix.mulVec] using hc


/-- Encode the nonnegative cost by a real PSD matrix. Symmetrizing is needed
because the real-linear functional is unconstrained on skew-Hermitian inputs. -/
private theorem matrix_of_cost (B : κ → Matrix δ δ ℂ) (Z : Matrix δ δ ℂ)
    (L : Matrix δ δ ℂ →ₗ[ℝ] ℝ) (p : ℕ)
    (hB : ∀ i, (B i).IsHermitian) (hZ : Z.PosSemidef)
    (hL : ∀ A : Matrix δ δ ℂ, A.PosSemidef → 0 ≤ L A) :
    ∃ R : Matrix κ κ ℝ, R.PosSemidef ∧ (∀ i, R i i = (p:ℝ) * L (B i * Z * B i)) ∧
      ∀ y : κ → ℝ, y ⬝ᵥ (R *ᵥ y) =
        (p:ℝ) * L ((∑ i, y i • B i) * Z * (∑ j, y j • B j)) := by
  let E : Matrix κ κ ℝ := Matrix.of fun i j => (p:ℝ) * L (B i * Z * B j)
  let R := (1/2:ℝ) • (E + Eᵀ)
  have eq (y : κ → ℝ) : y ⬝ᵥ (R *ᵥ y) =
      (p:ℝ) * L ((∑ i, y i • B i) * Z * (∑ j, y j • B j)) := by
    have symm : y ⬝ᵥ (R *ᵥ y) = y ⬝ᵥ (E *ᵥ y) := by
      unfold R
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
  refine ⟨R, Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (IsHermitian.ext ?_) ?_, ?_, eq⟩
  · intro i j
    simp only [R, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, star_trivial,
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
  · intro i
    simp only [R, E, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.of_apply, smul_eq_mul]
    ring

/-- An abstract weighted version of the trace argument. The map J may have
dependent rows, including the case where every row is zero. -/
theorem weighted_direction [DecidableEq κ] [Nonempty ι] (B : κ → Matrix δ δ ℂ)
    (Z : Matrix δ δ ℂ) (L : Matrix δ δ ℂ →ₗ[ℝ] ℝ) (p : ℕ) (d : κ → ℝ)
    (J : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)) (hcard : Fintype.card κ = 2 * Fintype.card ι)
    (hB : ∀ i, (B i).IsHermitian) (hZ : Z.PosSemidef)
    (hL : ∀ A : Matrix δ δ ℂ, A.PosSemidef → 0 ≤ L A)
    (hd : ∀ i, 0 < d i) (hc : ∀ i, (p:ℝ) * L (B i * Z * B i) ≤ d i / 64) :
    ∃ x : κ → ℝ, let V := ∑ i, x i • B i
                 let D := ∑ i, d i * (x i) ^ 2
                 J x = 0 ∧ 0 < D ∧ (p:ℝ) * L (V * Z * V) ≤ D / 32 := by
  let c (i : κ) := (Real.sqrt (d i))⁻¹
  let C (i : κ) := c i • B i
  have c_sq (i : κ) : c i ^ 2 = (d i)⁻¹ := by
    unfold c; rw [inv_pow, Real.sq_sqrt (hd i).le]
  have hC (i : κ) : (C i).IsHermitian := by
    change (c i • B i)ᴴ = c i • B i
    rw [Matrix.conjTranspose_smul, star_trivial, (hB i).eq]
  obtain ⟨R, hR, hr, heq⟩ := matrix_of_cost C Z L p hC hZ hL
  have diag (i : κ) : R i i ≤ 1 / 64 := by
    rw [hr]
    unfold C
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, c_sq,
      map_smul, smul_eq_mul, mul_left_comm]
    calc
      _ ≤ (d i)⁻¹ * (d i / 64) := mul_le_mul_of_nonneg_left (hc i) (inv_nonneg.mpr (hd i).le)
      _ = 1 / 64 := by rw [← mul_div_assoc, inv_mul_cancel₀ (hd i).ne']
  let S : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun y i => y i * c i
      map_add' := fun a b => by funext i; simp [add_mul]
      map_smul' := fun a b => by funext i; simp [mul_assoc] }
  obtain ⟨y, hj, hpos, hgood⟩ := kernel_column (J.comp S) hcard R hR diag
  have hw : (∑ i, d i * ((S y) i) ^ 2) = ∑ i, (y i)^2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    change d i * (y i * c i) ^ 2 = _
    rw [mul_pow, c_sq, mul_comm ((y i)^2), ← mul_assoc, mul_inv_cancel₀ (hd i).ne', one_mul]
  have hv : (∑ i, S y i • B i) = ∑ i, y i • C i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold C
    rw [smul_smul]
    rfl
  refine ⟨S y, hj, ?_, ?_⟩
  · rwa [hw]
  · rw [hw, hv, ← heq]
    exact hgood

/-- The direction needed in the descent step, in the original coordinates.
The velocity h moves the signs and u moves the scales. There is one row of the
slack Jacobian J per active sign and two real variables per row. -/
theorem good_direction [DecidableEq ι] [Nonempty ι] (X U : ι → Matrix δ δ ℂ)
    (Z : Matrix δ δ ℂ) (L : Matrix δ δ ℂ →ₗ[ℝ] ℝ) (p : ℕ) (ρ : ι → ℝ)
    (J : ((ι → ℝ) × (ι → ℝ)) →ₗ[ℝ] (ι → ℝ))
    (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian)
    (hZ : Z.PosSemidef) (hL : ∀ A : Matrix δ δ ℂ, A.PosSemidef → 0 ≤ L A)
    (hρ : ∀ i, 0 < ρ i) (hq : ∀ i, 0 ≤ L (U i))
    (hx : ∀ i, (p:ℝ) * L (X i * Z * X i) ≤ ρ i / 64 * L (U i))
    (hu : ∀ i, (p:ℝ) * L (U i * Z * U i) ≤ (4 / ρ i) / 64 * L (U i)) :
    ∃ h u : ι → ℝ,
      let V := ∑ i, (h i • X i + u i • U i)
      let D := ∑ i, (1 + L (U i)) * (ρ i * (h i)^2 + 4 * (u i)^2 / ρ i)
      J (h,u) = 0 ∧ 0 < D ∧ (p:ℝ) * L (V * Z * V) ≤ D / 32 := by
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
  obtain ⟨y, hj, hp, he⟩ := weighted_direction B Z L p d (J.comp split) hcard hB hZ hL hd hc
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
  refine ⟨h, u, hj, ?_, ?_⟩
  · rwa [hw]
  · rwa [hv, hw]

end MatrixDiscrepancy

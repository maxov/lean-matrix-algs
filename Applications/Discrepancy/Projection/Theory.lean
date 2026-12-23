import Applications.Discrepancy.Signing.Theory.Base
import Mathlib.Tactic.FieldSimp

/-!
# Rational projected columns

Take a rational matrix J with independent rows and a diagonal matrix D
with strictly positive rational weights. We verify the formula for the
D-orthogonal projection onto the kernel of J and show that the finite
list of rational columns includes a nonzero vector of low cost.

Only the proof of the ratio bound uses square roots. Neither the kernel
calculation nor the candidate list requires an irrational number.
-/

namespace MatrixDiscrepancy.RationalProjector
open Matrix

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (J : Matrix ι κ ℚ) (d : κ → ℚ)

def gram : Matrix ι ι ℚ := J * diagonal (fun i => (d i)⁻¹) * Jᵀ

/-- The weighted projector from lecture page 15. -/
noncomputable def proj : Matrix κ κ ℚ :=
  1 - diagonal (fun i => (d i)⁻¹) * Jᵀ * (gram J d)⁻¹ * J

variable (hi : LinearIndependent ℚ J.row) (hd : ∀ i, 0 < d i)
include hi hd

omit [DecidableEq ι] in
/-- Positive definiteness also covers the case of zero rows. -/
theorem gram_pos : (gram J d).PosDef := by
  have h : (diagonal (fun i => (d i)⁻¹)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
    · intro v hv
      rw [star_trivial]
      obtain ⟨i, hvi⟩ : ∃ i, v i ≠ 0 := by
        by_contra! he
        exact hv (funext he)
      unfold dotProduct
      apply Finset.sum_pos' _ ⟨i, Finset.mem_univ _, ?_⟩
      · intro j _
        rw [mulVec_diagonal, mul_left_comm, ← sq]
        exact mul_nonneg (inv_nonneg.mpr (hd j).le) (sq_nonneg _)
      · rw [mulVec_diagonal, mul_left_comm, ← sq]
        exact mul_pos (inv_pos.mpr (hd i)) (sq_pos_of_ne_zero hvi)
  simpa only [gram,conjTranspose_eq_transpose_of_trivial] using
    h.mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff.mpr hi)

theorem gram_inv : gram J d * (gram J d)⁻¹ = 1 :=
  mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (gram_pos J d hi hd).isUnit)

theorem projects_into_kernel : J * proj J d = 0 := by
  unfold proj
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    show J * diagonal _ * Jᵀ = gram J d from rfl, gram_inv J d hi hd, Matrix.one_mul, sub_self]

omit hi hd in
theorem fixes_kernel (v : κ → ℚ) (hv : J *ᵥ v = 0) : proj J d *ᵥ v = v := by
  unfold proj
  rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, hv, mulVec_zero, sub_zero]

theorem proj_idempotent : proj J d * proj J d = proj J d := by
  conv_lhs => lhs; unfold proj
  rw [sub_mul, Matrix.one_mul, Matrix.mul_assoc, projects_into_kernel J d hi hd, Matrix.mul_zero, sub_zero]

/-- Cyclicity directly computes the rank via the trace. -/
theorem proj_trace : (proj J d).trace = (Fintype.card κ : ℚ) - Fintype.card ι := by
  unfold proj
  rw [trace_sub, trace_one, trace_mul_cycle, ← Matrix.mul_assoc,
    show J * diagonal _ * Jᵀ = gram J d from rfl, gram_inv J d hi hd, trace_one]

theorem proj_weighted_symm (i j : κ) : d j * proj J d j i = d i * proj J d i j := by
  let D := diagonal d
  have hdD : D * diagonal (fun i => (d i)⁻¹) = 1 := by
    unfold D
    rw [diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (hd _).ne', diagonal_one]
  have hG : (gram J d)ᵀ = gram J d := by
    simpa only [gram,conjTranspose_eq_transpose_of_trivial] using (gram_pos J d hi hd).1.eq
  have hs : (D * proj J d)ᵀ = D * proj J d := by
    unfold proj
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hdD, Matrix.one_mul, transpose_sub, transpose_mul, transpose_mul, transpose_nonsing_inv,
      hG, transpose_transpose, ← Matrix.mul_assoc, show Dᵀ = D from diagonal_transpose _]
  have hab : (D * proj J d) j i = (D * proj J d) i j := congrArg (fun A => A i j) hs
  simpa only [D, diagonal_mul] using hab

/-- Square root of a real-cast weight. This is used only for the analysis. -/
noncomputable def scale (i : κ) : ℝ := Real.sqrt (d i : ℝ)

omit hi [Fintype κ] [DecidableEq κ] in
theorem scale_pos (i : κ) : 0 < scale d i := Real.sqrt_pos.mpr (Rat.cast_pos.mpr (hd i))

omit hi [Fintype κ] [DecidableEq κ] in
theorem scale_sq (i : κ) : scale d i ^ 2 = d i :=
  Real.sq_sqrt (Rat.cast_nonneg.mpr (hd i).le)

/-- Conjugating by the square root of D turns the rational weighted
projection into a real orthogonal projection. -/
noncomputable def euclidean : Matrix κ κ ℝ :=
  diagonal (scale d) * (proj J d).map (Rat.castHom ℝ) *
    diagonal (fun i => (scale d i)⁻¹)

omit hi hd in
theorem euclidean_apply (i j : κ) :
    euclidean J d i j = scale d i * (proj J d i j : ℝ) * (scale d j)⁻¹ := by
  unfold euclidean
  rw [mul_diagonal, diagonal_mul]
  rfl

theorem euclidean_hermitian : (euclidean J d).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  rw [star_trivial, euclidean_apply, euclidean_apply]
  have hb := congrArg (fun z : ℚ => (z : ℝ)) (proj_weighted_symm J d hi hd i j)
  simp only [Rat.cast_mul, ← scale_sq d hd] at hb
  have hs := (scale_pos d hd i).ne'
  have ht := (scale_pos d hd j).ne'
  field_simp
  exact hb

omit hi in
private theorem inverse_scale : diagonal (fun i => (scale d i)⁻¹) * diagonal (scale d) = 1 := by
  rw [diagonal_mul_diagonal]
  simp only [inv_mul_cancel₀ (scale_pos d hd _).ne', diagonal_one]

theorem euclidean_idempotent : euclidean J d * euclidean J d = euclidean J d := by
  unfold euclidean
  let A := (proj J d).map (Rat.castHom ℝ)
  let S := diagonal (scale d)
  let W := diagonal (fun i => (scale d i)⁻¹)
  have ha : A * A = A := by
    unfold A
    rw [← Matrix.map_mul, proj_idempotent J d hi hd]
  change S * A * W * (S * A * W) = S * A * W
  rw [← mul_assoc, ← mul_assoc, mul_assoc _ W S, show W * S = 1 from inverse_scale d hd,
    mul_one, mul_assoc S A A, ha]

theorem euclidean_trace :
    (euclidean J d).trace = (Fintype.card κ : ℝ) - Fintype.card ι := by
  unfold euclidean
  rw [trace_mul_cycle, inverse_scale d hd, one_mul]
  have he : ((proj J d).map (Rat.castHom ℝ)).trace = ((proj J d).trace : ℝ) := by
    unfold trace
    rw [Rat.cast_sum]
    rfl
  rw [he, proj_trace J d hi hd, Rat.cast_sub, Rat.cast_natCast, Rat.cast_natCast]

/-- Squared length of a rational column in the D metric. -/
def weight (v : κ → ℚ) : ℚ := ∑ j, d j * (v j)^2

/-- Coordinates of a rational vector after applying D^(1/2). -/
noncomputable def rescale (v : κ → ℚ) : κ → ℝ := fun j => scale d j * (v j : ℝ)

omit hi [DecidableEq κ] in
theorem weight_eq (v : κ → ℚ) :
    (weight d v : ℝ) = rescale d v ⬝ᵥ rescale d v := by
  unfold weight rescale dotProduct
  rw [Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Rat.cast_mul, Rat.cast_pow, ← scale_sq d hd]
  ring

omit hi in
private theorem rescale_col (i : κ) :
    rescale d ((proj J d).col i) = (scale d i) • (euclidean J d).col i := by
  funext j
  rw [Pi.smul_apply, col_apply, euclidean_apply, smul_eq_mul]
  unfold rescale
  rw [col_apply, mul_comm (scale d i), mul_assoc, inv_mul_cancel₀ (scale_pos d hd i).ne', mul_one]

/-- Given an arbitrary PSD cost in rescaled coordinates with the prescribed
trace budget, one of the actual rational columns achieves the desired ratio.
Here J has at most N rows and 2 N columns. -/
theorem rational_column (N : ℕ) (hn : 0 < N)
    (hrow : Fintype.card ι ≤ N) (hcol : Fintype.card κ = 2 * N)
    (R : Matrix κ κ ℝ) (hR : R.PosSemidef) (hbudget : R.trace ≤ (N:ℝ) / 32) :
    ∃ i : κ, let v := (proj J d).col i
             v ≠ 0 ∧ J *ᵥ v = 0 ∧ 0 < weight d v ∧
             rescale d v ⬝ᵥ (R *ᵥ rescale d v) ≤ (weight d v : ℝ) / 32 := by
  let P := euclidean J d
  have hp : P.IsHermitian := euclidean_hermitian J d hi hd
  have hpp : P * P = P := euclidean_idempotent J d hi hd
  have ht : (N : ℝ) ≤ P.trace := by
    unfold P
    rw [euclidean_trace J d hi hd, hcol]
    push_cast
    linarith only [show (Fintype.card ι : ℝ) ≤ N by exact_mod_cast hrow]
  have hpos : 0 < P.trace := lt_of_lt_of_le (by exact_mod_cast hn) ht
  obtain ⟨i, hi', hc⟩ := projected_column hR hp hpp hpos (by linarith only [ht, hbudget])
  let v := (proj J d).col i
  have hk : J *ᵥ v = 0 := by
    unfold v
    rw [← mulVec_single_one, mulVec_mulVec, projects_into_kernel J d hi hd, zero_mulVec]
  have he (j : κ) : P i j = P j i := by simpa using hp.apply j i
  have hs : rescale d v = scale d i • P.col i := rescale_col J d hd i
  have hw : (weight d v : ℝ) = (scale d i)^2 * P i i := by
    have h := congrArg (fun A : Matrix κ κ ℝ => A i i) hpp
    change (P * P) i i = P i i at h
    rw [Matrix.mul_apply] at h
    have eq : P.col i ⬝ᵥ P.col i = P i i := by simpa only [he, col_apply, dotProduct] using h
    rw [weight_eq d hd, hs, smul_dotProduct, dotProduct_smul, eq, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← sq]
  have hv : 0 < weight d v :=
    Rat.cast_pos.mp (show 0 < (weight d v : ℝ) from hw.symm ▸
      mul_pos (sq_pos_of_pos (scale_pos d hd i)) hi')
  have hne : v ≠ 0 := by
    intro hz
    simp [weight, hz] at hv
  refine ⟨i, hne, hk, hv, ?_⟩
  change rescale d v ⬝ᵥ (R *ᵥ rescale d v) ≤ (weight d v : ℝ) / 32
  have heq : P.col i ⬝ᵥ (R *ᵥ P.col i) = (P * R * P) i i := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [he, Matrix.mul_apply, Matrix.col_apply, dotProduct, Matrix.mulVec]
  rw [hw, hs, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, heq, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sq, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hc (sq_nonneg _)

/-- Original rational coordinates. The coordinatewise cost bounds imply
the trace budget. Both the selected vector and the final cost comparison
live entirely in the rationals. -/
theorem rational_cost_column (N : ℕ) (hn : 0 < N)
    (hrow : Fintype.card ι ≤ N) (hcol : Fintype.card κ = 2 * N)
    (E : Matrix κ κ ℚ) (hE : (E.map (Rat.castHom ℝ)).PosSemidef)
    (hdiag : ∀ i, E i i ≤ d i / 64) :
    ∃ i : κ, let v := (proj J d).col i
             v ≠ 0 ∧ J *ᵥ v = 0 ∧ 0 < weight d v ∧
             v ⬝ᵥ (E *ᵥ v) ≤ weight d v / 32 := by
  let A := E.map (Rat.castHom ℝ)
  let W := diagonal (fun i => (scale d i)⁻¹)
  let R := W * A * W
  have hW : Wᴴ = W := by rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
  have hR : R.PosSemidef := by simpa only [hW] using hE.conjTranspose_mul_mul_same W
  have hRdiag (i : κ) : R i i ≤ 1 / 64 := by
    have hs := (scale_pos d hd i).ne'
    have h' : (E i i : ℝ) ≤ (d i : ℝ) / 64 := by exact_mod_cast hdiag i
    unfold R W
    rw [mul_diagonal, diagonal_mul]
    change (scale d i)⁻¹ * (E i i : ℝ) * (scale d i)⁻¹ ≤ _
    calc
      _ = (E i i : ℝ) / (d i : ℝ) := by rw [← scale_sq d hd]; field_simp
      _ ≤ 1 / 64 := (div_le_iff₀ (Rat.cast_pos.mpr (hd i))).mpr (by linarith only [h'])
  have htr : R.trace ≤ (N : ℝ) / 32 := by
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hRdiag i)
    rw [Finset.sum_const, Finset.card_univ, hcol, nsmul_eq_mul] at ht
    push_cast at ht
    exact ht.trans (le_of_eq (by ring))
  obtain ⟨i, hne, hj, hp, hc⟩ := rational_column J d hi hd N hn hrow hcol R hR htr
  let v := (proj J d).col i
  let y := rescale d v
  have hw : W *ᵥ y = fun j => (v j : ℝ) := by
    funext j
    unfold W y rescale
    rw [mulVec_diagonal, inv_mul_cancel_left₀ (scale_pos d hd j).ne']
  have hvw : y ᵥ* W = fun j => (v j : ℝ) := by
    rw [← mulVec_transpose, show Wᵀ = W from diagonal_transpose _, hw]
  have heq : y ⬝ᵥ (R *ᵥ y) = ((v ⬝ᵥ (E *ᵥ v) : ℚ) : ℝ) := by
    unfold R
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hvw, hw]
    simp only [dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul, A, Matrix.map_apply]
    rfl
  refine ⟨i, hne, hj, hp, ?_⟩
  change y ⬝ᵥ (R *ᵥ y) ≤ (weight d v : ℝ) / 32 at hc
  rw [heq] at hc
  exact_mod_cast hc

end MatrixDiscrepancy.RationalProjector

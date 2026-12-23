import Applications.Discrepancy.Signing.Theory.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Reduction to a single upper bound by normalization and doubling. -/
namespace MatrixDiscrepancy

open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- A one-sided statement with unit variance budget and a power-of-two rank budget. -/
def NormalizedBound : Prop :=
  ∀ (ι δ : Type) [Fintype ι] [DecidableEq ι] [Fintype δ] [DecidableEq δ] (p : ℕ),
    2 ≤ p → ∀ B : ι → Matrix δ δ ℂ, (∀ i, (B i).IsHermitian) →
      (∀ i, (B i).rank ≤ 2^p) → ((p : ℝ) • (∑ i, (B i)^2) ≤ 1) →
      ∀ z : ι → ℝ, (∀ i, |z i| ≤ 1) →
      ∃ s : ι → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
        (∑ i, (s i - z i) • B i) ≤ (32 : ℝ) • (1 : Matrix δ δ ℂ)

namespace Normalization

variable {ι δ : Type} [Fintype ι] [Fintype δ] [DecidableEq δ]

/-- Store the positive and negative tests as the two diagonal blocks. -/
noncomputable def both (A : Matrix δ δ ℂ) : Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ :=
  fromBlocks A 0 0 (-A)

omit [Fintype δ] [DecidableEq δ] in
theorem both_hermitian (A : Matrix δ δ ℂ) (hA : A.IsHermitian) (a : ℝ) :
    (a • both A).IsHermitian := by
  have h : (both A).IsHermitian := hA.fromBlocks (by simp) hA.neg
  rw [IsHermitian, conjTranspose_smul, h.eq, star_trivial]

omit [DecidableEq δ] in
/-- The image of the scaled block matrix lies in two copies of the original image. -/
theorem both_rank (A : Matrix δ δ ℂ) (a : ℝ) :
    (a • both A).rank ≤ 2 * A.rank := by
  let E := LinearMap.range A.mulVecLin
  let join : E × E →ₗ[ℂ] ((δ ⊕ δ) → ℂ) :=
    { toFun := fun x => Sum.elim x.1.val x.2.val
      map_add' := by intro x y; funext i; cases i <;> rfl
      map_smul' := by intro a x; funext i; cases i <;> rfl }
  have inc : LinearMap.range (a • both A).mulVecLin ≤ LinearMap.range join := by
    rintro _ ⟨v, rfl⟩
    refine ⟨(A.mulVecLin.rangeRestrict (a • (v ∘ Sum.inl)),
      A.mulVecLin.rangeRestrict ((-a) • (v ∘ Sum.inr))), ?_⟩
    change Sum.elim (A *ᵥ (a • (v ∘ Sum.inl))) (A *ᵥ ((-a) • (v ∘ Sum.inr))) =
      (a • both A) *ᵥ v
    rw [smul_mulVec, both, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero,
      zero_add, neg_mulVec, mulVec_smul, mulVec_smul, neg_smul]
    funext i
    cases i <;> simp
  simp only [← Matrix.finrank_range_mulVecLin]
  refine (Submodule.finrank_mono inc).trans (join.finrank_range_le.trans ?_)
  rw [Module.finrank_prod, two_mul]

omit [DecidableEq δ] in
/-- A positive semidefinite matrix gives a positive semidefinite doubled variance. -/
theorem diag_psd {A : Matrix δ δ ℂ} (hA : A.PosSemidef) :
    (fromBlocks A 0 0 A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hA.1.fromBlocks (by simp) hA.1, fun v => ?_⟩
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  rw [dotProduct_block]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg (v ∘ Sum.inl)) (hA.dotProduct_mulVec_nonneg (v ∘ Sum.inr))

omit [Fintype δ] [DecidableEq δ] in
theorem both_sum (A : ι → Matrix δ δ ℂ) (w : ι → ℝ) (a : ℝ) :
    (∑ i, w i • a • both (A i)) = both (a • ∑ i, w i • A i) := by
  rw [Finset.smul_sum]
  ext i j
  cases i <;> cases j <;> simp [Matrix.sum_apply, both, Finset.sum_neg_distrib, smul_comm a]

theorem both_variance (A : ι → Matrix δ δ ℂ) (p a : ℝ)
    (hA : (p * a^2) • (∑ i, (A i)^2) ≤ 1) :
    p • (∑ i, (a • both (A i)) ^ 2) ≤ 1 := by
  rw [Matrix.le_iff] at hA ⊢
  convert diag_psd hA using 1
  ext i j
  cases i <;> cases j <;>
    simp [smul_pow, both, fromBlocks_diagonal_pow, Matrix.sum_apply, Matrix.one_apply, ← Finset.mul_sum, mul_assoc]

noncomputable local instance matrixOpStar : CStarAlgebra (Matrix δ δ ℂ) where

/-- Reading off the two diagonal blocks bounds both spectral extremes. -/
theorem norm_of_both {A : Matrix δ δ ℂ} (hA : A.IsHermitian)
    (h : both A ≤ (32 : ℝ) • (1 : Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ)) : ‖A‖ ≤ 32 := by
  rw [Matrix.le_iff] at h
  have hu : A ≤ algebraMap ℝ (Matrix δ δ ℂ) 32 := by
    rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one]
    have h₁ := h.submatrix Sum.inl
    simp only [submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply, submatrix_one _ Sum.inl_injective] at h₁
    exact h₁
  have hl : algebraMap ℝ (Matrix δ δ ℂ) (-32) ≤ A := by
    rw [map_neg, neg_le, Matrix.le_iff, Algebra.algebraMap_eq_smul_one]
    have h₂ := h.submatrix Sum.inr
    simp only [submatrix_sub, submatrix_smul, Pi.sub_apply, Pi.smul_apply, submatrix_one _ Sum.inr_injective] at h₂
    exact h₂
  rcases subsingleton_or_nontrivial (Matrix δ δ ℂ) with hsub | hnon
  · simp [Subsingleton.elim A 0]
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum A hA.isSelfAdjoint with hx | hx
  · exact (le_algebraMap_iff_spectrum_le hA.isSelfAdjoint).mp hu _ hx
  · exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum hA.isSelfAdjoint).mp hl _ hx)

omit [DecidableEq δ] in
theorem sum_square_nonneg (A : ι → Matrix δ δ ℂ) (hA : ∀ i, (A i).IsHermitian) :
    0 ≤ ∑ i, A i * A i := by
  refine Finset.sum_nonneg fun i _ => ?_
  simpa only [(hA i).eq] using (posSemidef_conjTranspose_mul_self (A i)).nonneg

theorem zero_variance (A : ι → Matrix δ δ ℂ) (hA : ∀ i, (A i).IsHermitian)
    (h : ‖∑ i, A i ^ 2‖ = 0) (i : ι) : A i = 0 := by
  have hn (j : ι) (_ : j ∈ Finset.univ) : 0 ≤ (A j) ^ 2 := by
    simpa only [pow_two, (hA j).eq] using (posSemidef_conjTranspose_mul_self (A j)).nonneg
  have hi := (Finset.sum_eq_zero_iff_of_nonneg hn).mp (norm_eq_zero.mp h) i (Finset.mem_univ _)
  apply conjTranspose_mul_self_eq_zero.mp
  rw [(hA i).eq, ← sq, hi]

theorem normalized_variance (A : ι → Matrix δ δ ℂ) (hA : ∀ i, (A i).IsHermitian)
    (p : ℝ) (hp : 0 < p) (h : 0 < ‖∑ i, (A i)^2‖) :
    (p * (Real.sqrt p * Real.sqrt ‖∑ i, (A i)^2‖)⁻¹ ^ 2) • (∑ i, (A i)^2) ≤ 1 := by
  let S := ∑ i, (A i)^2
  have hn : 0 ≤ S := by simpa only [S, pow_two] using sum_square_nonneg A hA
  have hu := (IsSelfAdjoint.of_nonneg hn).le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at hu
  have hmul : p * (Real.sqrt p * Real.sqrt ‖S‖)⁻¹ ^ 2 * ‖S‖ = 1 := by
    change 0 < ‖S‖ at h
    rw [inv_pow, mul_pow, Real.sq_sqrt hp.le, Real.sq_sqrt h.le]
    field_simp
  have hc : 0 ≤ p * (Real.sqrt p * Real.sqrt ‖S‖)⁻¹ ^ 2 := mul_nonneg hp.le (sq_nonneg _)
  have hb := smul_le_smul_of_nonneg_left hu hc
  rw [smul_smul, hmul, one_smul] at hb
  exact hb

end Normalization

open Normalization in
/-- Doubling simultaneously controls both tails of the final Hermitian matrix.
The normalizing scalar is positive except when every input is zero. -/
theorem signing_of_normalized (hn : NormalizedBound) : SigningBound := by
  intro n d r _ A hA hRank z hz
  let p := max 2 (Nat.clog 2 (2 * r))
  let σ := Real.sqrt ‖∑ i, (A i)^2‖
  let L := Real.sqrt p * σ
  have hp : 2 ≤ p := le_max_left _ _
  have hp' : 0 < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hpow : 2 * r ≤ 2 ^ p :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (le_max_right _ _)
  rcases (norm_nonneg (∑ i, (A i)^2)).eq_or_lt with hzero | hpos
  · have hall := zero_variance A hA hzero.symm
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    simp [hall]
  have hL : 0 < L := mul_pos (Real.sqrt_pos.mpr hp') (Real.sqrt_pos.mpr hpos)
  let B := fun i => L⁻¹ • both (A i)
  have hB (i) : (B i).IsHermitian := both_hermitian _ (hA i) _
  have hrB (i) : (B i).rank ≤ 2 ^ p :=
    (both_rank (A i) L⁻¹).trans ((Nat.mul_le_mul_left 2 (hRank i)).trans hpow)
  have hv : (p : ℝ) • (∑ i, (B i)^2) ≤ 1 :=
    both_variance A p L⁻¹ (normalized_variance _ hA _ hp' hpos)
  obtain ⟨s, hs, hb⟩ := hn (Fin n) (Fin d ⊕ Fin d) p hp B hB hrB hv z hz
  refine ⟨s, hs, ?_⟩
  let w := fun i => s i - z i
  let Y := ∑ i, w i • A i
  have hYY : (L⁻¹ • Y).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial]
    dsimp only [Y]
    rw [conjTranspose_sum]
    simp only [conjTranspose_smul, star_trivial, fun i => (hA i).eq]
  have hu : both (L⁻¹ • Y) ≤ (32 : ℝ) • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℂ) := by
    unfold Y
    rw [← both_sum A w L⁻¹]
    exact hb
  have ht := norm_of_both hYY hu
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hL).le,
    inv_mul_le_iff₀ hL] at ht
  change ‖Y‖ ≤ 32 * Real.sqrt p * σ
  rw [mul_assoc, mul_comm (32 : ℝ)]
  exact ht

end MatrixDiscrepancy

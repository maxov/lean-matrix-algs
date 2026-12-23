import Applications.Cut.Nonuniform.Embedding.Theory.Base
import Mathlib.Analysis.Matrix.Order

/-! Real Gram representations from Mathlib's positive semidefinite matrices.
The factor has one coordinate per vertex, including for singular forms. -/

noncomputable section
open Finset
namespace SC
variable {V : Type} [Fintype V]

/-- Symmetry and the ordered-pair quadratic form express Mathlib's
positive semidefiniteness criterion. -/
theorem posSemidef_iff (Q : V → V → ℝ) :
    (Matrix.of Q).PosSemidef ↔ (∀ x y, Q x y = Q y x) ∧
      (∀ f : V → ℝ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  apply and_congr
  · constructor
    · intro h x y
      simpa only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply] using
        congrArg (fun A : Matrix V V ℝ => A y x) h.eq
    · intro h
      ext x y
      simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply, h y x]
  · simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_sum, mul_assoc]

open scoped MatrixOrder in
/-- A symmetric positive semidefinite real matrix admits an exact real Gram
factorization with at most one coordinate per vertex. -/
theorem real_gram (Q : V → V → ℝ) (hs : ∀ x y, Q x y = Q y x)
    (hp : ∀ f : V → ℝ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y) :
    ∃ (n : ℕ) (v : V → Fin n → ℝ), n ≤ Fintype.card V ∧ ∀ x y, Q x y = ∑ i, v x i * v y i := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp
    ((posSemidef_iff Q).mpr ⟨hs, hp⟩).nonneg
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V, fun x i => B (e.symm i) x, le_rfl, fun x y => ?_⟩
  change Matrix.of Q x y = _
  rw [hB, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
  simpa only [Matrix.conjTranspose_apply, star_trivial] using
    (e.symm.sum_comp (fun i => B i x * B i y)).symm

/-- Passing from a real positive semidefinite matrix to vectors preserves its
squared distances and requires at most one coordinate per vertex. -/
theorem real_distances (Q : V → V → ℝ) (hs : ∀ x y, Q x y = Q y x)
    (hp : ∀ f : V → ℝ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y) :
    ∃ (n : ℕ) (v : V → Fin n → ℝ), n ≤ Fintype.card V ∧
      ∀ x y, energy (v x - v y) = Q x x + Q y y - 2 * Q x y := by
  obtain ⟨n, v, hn, hv⟩ := real_gram Q hs hp
  refine ⟨n, v, hn, fun x y => ?_⟩
  rw [hv x x, hv y y, hv x y, dist_of_gram]

/-- The Gram matrix of any finite-dimensional real vector family is symmetric
and positive semidefinite and has the prescribed squared distances. -/
theorem vectors_psd {I : Type} [Fintype I] (v : V → I → ℝ) :
    ∃ Q : V → V → ℝ, (∀ x y, Q x y = Q y x) ∧
      (∀ f : V → ℝ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y) ∧
      ∀ x y, energy (v x - v y) = Q x x + Q y y - 2 * Q x y := by
  let B : Matrix I V ℝ := Matrix.of fun i x => v x i
  let Q := fun x y => ∑ i, v x i * v y i
  have he : Matrix.of Q = B.conjTranspose * B := by
    ext x y
    simp [Matrix.mul_apply, B, Q]
  have h : (Matrix.of Q).PosSemidef := he.symm ▸ Matrix.posSemidef_conjTranspose_mul_self B
  obtain ⟨hs, hp⟩ := (posSemidef_iff _).mp h
  exact ⟨Q, hs, hp, dist_of_gram v⟩

/-- A distance function has a positive semidefinite Gram representation exactly
when it has a squared Euclidean representation in at most `Fintype.card V` coordinates. -/
theorem real_distances_iff (d : V → V → ℝ) :
    (∃ Q : V → V → ℝ, (∀ x y, Q x y = Q y x) ∧
      (∀ f : V → ℝ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y) ∧
      ∀ x y, d x y = Q x x + Q y y - 2 * Q x y) ↔
    ∃ (n : ℕ) (v : V → Fin n → ℝ), n ≤ Fintype.card V ∧ ∀ x y, d x y = energy (v x - v y) := by
  constructor
  · rintro ⟨Q, hs, hp, hd⟩
    obtain ⟨n, v, hn, hv⟩ := real_distances Q hs hp
    exact ⟨n, v, hn, fun x y => (hd x y).trans (hv x y).symm⟩
  · rintro ⟨n, v, _, hv⟩
    obtain ⟨Q, hs, hp, hd⟩ := vectors_psd v
    exact ⟨Q, hs, hp, fun x y => (hv x y).trans (hd x y)⟩

end SC

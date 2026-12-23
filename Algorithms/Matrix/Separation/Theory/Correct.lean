import Algorithms.Matrix.Separation.Theory.Positive
import Algorithms.Matrix.Separation.Theory.Directions

/-! Exact separation, with a rational witness valid also over the reals.
The hypothesis on the input is symmetry, and no rank promise is needed. -/
namespace MatrixAlgorithms.PSD
open Matrix MatrixAlgorithms.Rational
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {v : Fin n → ℚ}

private theorem sweep_negative {rows : List (Fin n)} {Q : Table n}
    (lift : Lift A Q) (sym : ∀ a b, Q a b = Q b a) (bad : sweep rows Q = some v) :
    v ⬝ᵥ A.mulVec v < 0 := by
  induction rows generalizing Q with
  | nil => contradiction
  | cons i rows ih =>
    cases e : detect Q i with
    | some j =>
      rw [sweep,e,Option.some.injEq] at bad
      exact bad ▸ lift.negative sym e
    | none =>
      exact ih (lift.step sym i) (residual_symm sym _) (by simpa [sweep,e,freeze_eq] using bad)

/-- A returned vector cuts off the input strictly. -/
theorem separate_negative (sym : Aᵀ = A) (h : separate A = some v) :
    v ⬝ᵥ A.mulVec v < 0 :=
  sweep_negative (rows := List.finRange n) (lift_augment A) (augment_symm sym) h

theorem separate_negative_real (sym : Aᵀ = A) (h : separate A = some v) :
    let x := fun i => (v i : ℝ)
    x ⬝ᵥ (A.map (fun q => (q : ℝ))).mulVec x < 0 := by
  simpa [mulVec,dotProduct,Rat.cast_sum] using
    (Rat.cast_lt_zero (K := ℝ)).mpr (separate_negative sym h)

/-- Failure to find a violated inequality is a certificate over all real
vectors, including for singular inputs. -/
theorem separate_eq_none (sym : Aᵀ = A) :
    separate A = none ↔ (A.map (fun q => (q : ℝ))).PosSemidef := by
  refine ⟨separate_pos sym,fun psd => ?_⟩
  cases e : separate A with
  | none => rfl
  | some v =>
    have pos := psd.dotProduct_mulVec_nonneg (fun i => (v i : ℝ))
    rw [star_trivial] at pos
    exact ((separate_negative_real sym e).not_ge pos).elim

end MatrixAlgorithms.PSD

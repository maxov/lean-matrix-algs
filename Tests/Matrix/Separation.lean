import Algorithms.Matrix.Separation.Theory.Height
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Executable checks for zero columns, singular forms and indefinite pairs. -/
namespace Tests.Matrix.Separation
open MatrixAlgorithms.PSD

#guard (separate (0 : Matrix (Fin 0) (Fin 0) ℚ)).isNone
#guard (separate !![0,0;0,1]).isNone
#guard (separate !![4,2;2,1]).isNone

private def entries {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :=
  (separate A).map List.ofFn

#guard entries !![1,2;2,1] == some [-2,1]
#guard entries !![0,-2;-2,3] == some [-4,-4]

-- The first elimination leaves a zero diagonal and a nonzero off-diagonal.
-- Lift both coordinates of this indefinite pair through the previous pivot.
#guard entries !![4,2,2;2,1,3;2,3,1] == some [-3/2,-1,4]

example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (sym : A.transpose = A) :
    (A.map (fun q => (q : ℝ))).PosSemidef ∨
    ∃ v : Fin n → ℚ, dotProduct v (A.mulVec v) < 0 := by
  cases h : separate A with
  | none => exact .inl ((separate_eq_none sym).mp h)
  | some v => exact .inr ⟨v,separate_negative sym h⟩

example {n b : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (sym : A.transpose = A)
    (small : ∀ i j, MatrixAlgorithms.Rational.Small (A i j) (2^b))
    {v : Fin n → ℚ} (h : separate A = some v) (i : Fin n) :
    (v i).den ≤ 2^witnessBits n b := (separate_small sym small h i).2

end Tests.Matrix.Separation

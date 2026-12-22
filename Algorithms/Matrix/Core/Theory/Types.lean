import Mathlib.Basic.Real.Basic

/-! Vector inputs for algebraic RAM programs. -/
namespace MatrixAlgorithms

abbrev Vec (n : ℕ) := Fin n → ℝ

structure Vector.PairInput (K : Type := ℝ) where
  n : ℕ
  x : Fin n → K
  y : Fin n → K

end MatrixAlgorithms

import Mathlib.Basic.Real.Basic

/-! Mathematical vector inputs shared by both sets of machine certificates. -/
namespace MatrixAlgorithms

abbrev Vec (n : ℕ) := Fin n → ℝ

structure Vector.PairInput where
  n : ℕ
  x : Vec n
  y : Vec n

end MatrixAlgorithms

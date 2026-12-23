import Algorithms.Matrix.Freivalds

/-! On a correct matrix product even a fixed tape gives exact acceptance. -/
open MatrixAlgorithms

theorem Examples.Freivalds.fixed_tape {n : ℕ} (A B : Dense.Mat n n) (bits : List Bool) :
    Freivalds.accepts A B (A * B) 5 bits = true :=
  Matrix.Freivalds.complete A B (A * B) rfl 5 bits

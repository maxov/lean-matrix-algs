import AlgorithmMath.Matrix.Solver.Convergence

open MatrixAlgorithms MatrixAlgorithms.Richardson

-- Specialize the general contraction estimate to a positive diagonal.
example {n : ℕ} (d x z : Vec n) (pos : ∀ i, 0 < d i) (k : ℕ) :
    l2 (richardson (Matrix.diagonal d).mulVecLin
      (Matrix.diagonal (fun i => 1 / d i)).mulVecLin
      ((Matrix.diagonal d).mulVecLin z) x (1/2) k - z) ≤ (1/2)^k * l2 (x-z) :=
  convergence _ _ _ x z _ _ rfl (diagonalHalf d pos) k

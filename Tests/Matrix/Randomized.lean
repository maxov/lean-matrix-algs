import Algorithms.Matrix.Freivalds.Law

open MatrixAlgorithms MatrixAlgorithms.Freivalds Cslib
open scoped ENNReal

-- The false-product hypothesis is needed for both bounds.
example {n k len : ℕ} (A B C : Dense.Mat n n) (ne : A * B ≠ C)
    (bits : ProbComp (List Bool)) (fair : bits.eval = BitString.uniformList len)
    (enough : k*n ≤ len) :
    bits.eval.map (accepts A B C k) true ≤ (1/2 : ℝ≥0∞)^k ∧
    bits.expect (fun l => ↑(rounds A B C k l * fee n + 20)) ≤
      2 * (fee n : ℝ≥0∞) + 20 :=
  ⟨sound A B C ne fair enough, (expected A B C ne fair enough).2⟩

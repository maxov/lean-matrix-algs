import Applications.Discrepancy.Signing.Theory.Existence

open MatrixDiscrepancy
open scoped Matrix.Norms.L2Operator

-- Extract a signing for a zero starting point without an algorithmic hypothesis.
example (n d r : ℕ) (hr : 1 ≤ r) (A : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (herm : ∀ i, (A i).IsHermitian) (rank : ∀ i, (A i).rank ≤ r) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      ‖Matrix.toEuclideanLin (∑ i, s i • A i) |>.toContinuousLinearMap‖ ≤
        32 * Real.sqrt ((max 2 (Nat.clog 2 (2*r)) : ℕ) : ℝ) *
          Real.sqrt ‖Matrix.toEuclideanLin (∑ i, A i ^ 2) |>.toContinuousLinearMap‖ := by
  simpa only [sub_zero] using signing_operatorNorm n d r hr A herm rank
    (fun _ => 0) (by simp)

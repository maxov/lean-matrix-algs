import Algorithms.Solvers.Chebyshev.Theory.Iteration
import Algorithms.Matrix.Core.Theory.RationalVector

/-! A rational Chebyshev solve agrees with its real interpretation. -/
namespace MatrixAlgorithms.Chebyshev.Rational
open RationalVector

variable {n : ℕ}

private theorem weight_cast (m M : ℚ) (k : ℕ) :
    ((weight m M k : ℚ) : ℝ) = weight (m : ℝ) (M : ℝ) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [weight]
  | one => simp [weight]
  | more k ih ih' => simp [weight, ih, ih']

/-- Rational execution agrees with real execution for every iteration count.
The real and rational actions only need to agree on embedded vectors. -/
theorem solve_embed {f g : Vector ℚ n → Vector ℚ n} {A B : Vec n → Vec n}
    (hf : ∀ y, embed (f y) = A (embed y)) (hg : ∀ y, embed (g y) = B (embed y))
    (b x : Vector ℚ n) (m M : ℚ) (k : ℕ) :
    embed (solve f g b x m M k) = solve A B (embed b) (embed x) (m : ℝ) (M : ℝ) k := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [solve_one, embed_add, embed_smul, hg, embed_sub, hf]
  | more k ih ih' =>
    rw [solve_succ_succ, solve_succ_succ]
    simp [embed_add, embed_smul, hg, embed_sub, hf, weight_cast, ih, ih']

end MatrixAlgorithms.Chebyshev.Rational

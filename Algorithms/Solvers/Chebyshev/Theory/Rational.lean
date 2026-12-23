import Algorithms.Solvers.Chebyshev.Theory.Iteration
import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Executing the iteration on arrays of rationals

The `Vector` operations materialize intermediate arrays. An application may
supply any pair of rational operators compatible with their real actions.
The dense product is one executable example.
-/
namespace MatrixAlgorithms.Chebyshev.Rational
open Matrix

variable {n : ℕ}

/-- Dense product on an array. -/
def product (A : Matrix (Fin n) (Fin n) ℚ) (v : Vector ℚ n) : Vector ℚ n :=
  Vector.ofFn (A *ᵥ v.get)

noncomputable section

def embed (x : Vector ℚ n) : Vec n := fun i => (x[i.val] : ℝ)

theorem product_embed (A : Matrix (Fin n) (Fin n) ℚ) (v : Vector ℚ n) :
    embed (product A v) = (A.map (Rat.castHom ℝ)).mulVecLin (embed v) := by
  ext i
  simp [product, embed, mulVec, dotProduct]
  rfl

private theorem embed_add (u v : Vector ℚ n) : embed (u + v) = embed u + embed v := by
  ext i
  simp [embed]

private theorem embed_sub (u v : Vector ℚ n) : embed (u - v) = embed u - embed v := by
  ext i
  simp [embed]

private theorem embed_smul (a : ℚ) (v : Vector ℚ n) :
    embed (a • v) = (a : ℝ) • embed v := by
  ext i
  simp [embed]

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

end
end MatrixAlgorithms.Chebyshev.Rational

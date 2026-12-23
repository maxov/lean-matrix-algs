import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Rational arrays for verified vector algorithms

Materialize finite arrays over ℚ and transport a calculation to real vectors
via entrywise inclusion. The casts commute with a dense product and the
vector operations used by Chebyshev and conjugate gradient iterations.
-/
namespace MatrixAlgorithms.RationalVector
open Matrix

variable {n : ℕ}

/-- Dense product on an array. -/
def product (A : Matrix (Fin n) (Fin n) ℚ) (v : Vector ℚ n) : Vector ℚ n :=
  Vector.ofFn (A *ᵥ v.get)

def dot (u v : Vector ℚ n) : ℚ := dotProduct u.get v.get

noncomputable section

def embed (x : Vector ℚ n) : Vec n := fun i => (x[i.val] : ℝ)

theorem product_embed (A : Matrix (Fin n) (Fin n) ℚ) (v : Vector ℚ n) :
    embed (product A v) = (A.map (Rat.castHom ℝ)).mulVecLin (embed v) := by
  ext i
  simp [product, embed, mulVec, dotProduct]
  rfl

theorem embed_add (u v : Vector ℚ n) : embed (u + v) = embed u + embed v := by
  ext i
  simp [embed]

theorem embed_sub (u v : Vector ℚ n) : embed (u - v) = embed u - embed v := by
  ext i
  simp [embed]

theorem embed_smul (a : ℚ) (v : Vector ℚ n) :
    embed (a • v) = (a : ℝ) • embed v := by
  ext i
  simp [embed]

theorem dot_embed (u v : Vector ℚ n) :
    (dot u v : ℝ) = dotProduct (embed u) (embed v) := by
  simp [dot, dotProduct, embed]
  rfl

end
end MatrixAlgorithms.RationalVector

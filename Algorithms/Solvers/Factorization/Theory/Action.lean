import Algorithms.Solvers.Factorization.Theory
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Linear maps for the ordered edits, diagonal division and their composition. -/
namespace MatrixAlgorithms.SparseFactor
noncomputable section

variable {n : ℕ}

def runLinear (l : List (Edit n)) : Vec n →ₗ[ℝ] Vec n where
  toFun := run l
  map_add' x y := by
    induction l generalizing x y with
    | nil => rfl
    | cons e l ih =>
      change run l (e.apply (x+y)) = run l (e.apply x) + run l (e.apply y)
      rw [← ih]
      congr 1
      funext i
      simp [Edit.apply,Pi.single_apply]
      split <;> ring
  map_smul' a x := by
    induction l generalizing x with
    | nil => rfl
    | cons e l ih =>
      change run l (e.apply (a • x)) = a • run l (e.apply x)
      change ∀ x, run l (a • x) = a • run l x at ih
      rw [← ih]
      congr 1
      funext i
      simp [Edit.apply,Pi.single_apply]
      split <;> ring

def divideLinear (d : Vec n) : Vec n →ₗ[ℝ] Vec n where
  toFun := divide d
  map_add' x y := by funext i; simp [divide,add_div]
  map_smul' a x := by funext i; simp [divide,mul_div_assoc]

def action (l : List (Edit n)) (d : Vec n) : Vec n →ₗ[ℝ] Vec n :=
  (runLinear (transposed l)).comp ((divideLinear d).comp (runLinear l))

theorem action_congr {l l' : List (Edit n)} {d d' : Vec n}
    (same : run l = run l') (pivots : d = d') : action l d = action l' d' := by
  apply LinearMap.ext
  intro x
  change run (transposed l) (divide d (run l x)) =
    run (transposed l') (divide d' (run l' x))
  rw [transpose_action same, same, pivots]

theorem action_correct (F : Factor n) (x : Vec n) : action F.ops F.pivot x = correct F x := rfl

end
end MatrixAlgorithms.SparseFactor

import Algorithms.Matrix.Core.Theory.Types
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Shifted weighted normal equations. -/
namespace MatrixAlgorithms
open scoped Matrix
noncomputable section

variable {m n : ℕ}

def normal (A : Matrix (Fin m) (Fin n) ℝ) (d : Vec m) (μ : ℝ) :=
  Aᵀ * Matrix.diagonal d * A + μ • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem normal_apply (A : Matrix (Fin m) (Fin n) ℝ) (d : Vec m) (μ : ℝ) (x : Vec n) :
    (normal A d μ).mulVecLin x =
      Aᵀ *ᵥ (Matrix.diagonal d *ᵥ (A *ᵥ x)) + μ • x := by
  rw [Matrix.mulVecLin_apply,normal,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]

end
end MatrixAlgorithms

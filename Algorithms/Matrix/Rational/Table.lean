import Algorithms.Matrix.RowMajor.Layout
import Algorithms.Matrix.Elimination.Theory.GaussJordan
import Algorithms.Machine.Rational.Transfer

/-! Rational matrix inputs have the same length headers and row order.
Casting a result preserves singular outputs as well as ordinary solutions. -/
namespace MatrixAlgorithms.Rational
open MatrixAlgorithms.Dense MatrixAlgorithms.Elimination Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open scoped Matrix
noncomputable section
variable {m n w : ℕ}

def table (a : Table ℚ) : Table := ⟨a.m,a.n,a.A.map (Rat.castHom ℝ)⟩
def square (a : Square ℚ) : Square := ⟨a.n,a.A.map (Rat.castHom ℝ)⟩

theorem table_cast (a : Table ℚ) :
    tableEnc.encode (table a) = ((tableEnc ℚ).encode a).map RAMLib.Algebraic.Rational.value := by
  have h := RAMLib.Algebraic.Rational.vector_cast (flat a.A)
  exact congrArg (fun l => (.inl a.m : ℕ ⊕ ℝ) :: .inl a.n :: l) h

theorem square_cast (a : Square ℚ) :
    squareEnc.encode (square a) = ((squareEnc ℚ).encode a).map RAMLib.Algebraic.Rational.value :=
  table_cast a.table

theorem map_inverse (A : Matrix (Fin n) (Fin n) ℚ) :
    (A.map (Rat.castHom ℝ))⁻¹ = (A⁻¹).map (Rat.castHom ℝ) := by
  by_cases h : IsUnit A.det
  · rw [Matrix.inv_eq_left_inv (gaussJordan_map_mul A (Rat.castHom ℝ) h),gaussJordan_eq]
  have hr : ¬ IsUnit (A.map (Rat.castHom ℝ)).det := by
    rw [← RingHom.mapMatrix_apply,← RingHom.map_det]
    simpa only [isUnit_iff_ne_zero,map_ne_zero_iff _ (Rat.castHom ℝ).injective] using h
  rw [Matrix.nonsing_inv_apply_not_isUnit _ hr,Matrix.nonsing_inv_apply_not_isUnit _ h]
  exact (Matrix.map_zero _ (map_zero (Rat.castHom ℝ))).symm

theorem map_solution (A : Matrix (Fin n) (Fin n) ℚ) (b : Fin n → ℚ) :
    (A.map (Rat.castHom ℝ))⁻¹ *ᵥ (Rat.castHom ℝ ∘ b) =
      Rat.castHom ℝ ∘ (A⁻¹ *ᵥ b) := by
  rw [map_inverse]
  exact (funext ((Rat.castHom ℝ).map_mulVec _ _)).symm

end
end MatrixAlgorithms.Rational

import AlgorithmMath.Matrix.Elimination.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace MatrixAlgorithms
open Matrix

/-- Testing the determinant of the row Gram matrix works over any ordered field. -/
theorem row_gram_iff {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (M : Matrix ι κ K) :
    (M * Mᵀ).det ≠ 0 ↔ LinearIndependent K M.row := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← mulVec_surjective_iff_isUnit,
    mulVec_surjective_iff_rank_eq_card,rank_self_mul_transpose,
    linearIndependent_iff_card_eq_finrank_span,Set.finrank,finrank_span_range_row,eq_comm]

namespace Dense
open MatrixAlgorithms.Elimination
noncomputable section

def gramFlag (a : Table) := success (a.A * a.Aᵀ)

theorem gramFlag_eq_one (a : Table) : gramFlag a = 1 ↔ LinearIndependent ℝ a.A.row := by
  rw [← row_gram_iff]
  simp [gramFlag,success]

end
end Dense
end MatrixAlgorithms

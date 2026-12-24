import Algorithms.Matrix.Rational.Binary.Equations
import Algorithms.Matrix.Rational.Theory.RealEquations
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Dependent rows, a skipped first column, inconsistent data, and zero sizes. -/
namespace Tests.Bits.Equations
open MatrixAlgorithms.Rational.Equations Cslib Cslib.LinearAlgebra Turing.MultiTapeTM

private def A := (!![0,3,2;0,6,4] : Matrix (Fin 2) (Fin 3) ℚ)
private def b : Fin 2 → ℚ := ![5,10]

#guard consistent A b
#guard !consistent A ![5,11]
#guard free A == [0,2]
#guard List.ofFn (offset A b) == [0,5/3,0]
#guard Binary.lift (RowTable.ofMatrix A) [5,10] [-2,1] == [-2,1,1]
#guard Binary.lift (RowTable.ofMatrix !![(1/7 : ℚ)]) [3] [] == [21]
#guard Binary.lift ⟨0,2,[]⟩ [] [1/2,2] == [1/2,2]
#guard Binary.lift ⟨0,0,[]⟩ [] [] == []
#guard (Binary.solution ⟨1,0,[[]]⟩ [1]).isNone

example {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℚ) (r : Fin m → ℚ) (R : ℝ)
    {x : Fin d → ℝ} (h : (M.map (Rat.castHom ℝ)).mulVec x = fun i => (r i : ℝ))
    (hx : ∀ i, |x i| ≤ R) :
    consistent M r = true ∧ ∃ y, (∀ i, |y i| ≤ R) ∧ liftReal M r y = x :=
  ⟨(consistent_iff_real M r).mpr ⟨x,h⟩,project M x,project_bounded M hx,liftReal_project M r h⟩

example : ComputableInPolyTime (fun p : LinearSystemInput × List ℚ =>
    Binary.lift p.1.matrix p.1.rhs p.2) (encProd LinearSystemInput.enc (encList encRat))
    (encList encRat) := by
  open scoped LinearSystemInput in
    polytime

end Tests.Bits.Equations

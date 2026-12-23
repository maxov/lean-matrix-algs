import Algorithms.Matrix.Rational.Binary

/-! Dimension-independent binary transformations and zero-dimensional boundary cases. -/
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.Rational.Binary
open scoped Matrix RatTable

section Client
attribute [local irreducible] mulVec rankOne dot

example : ComputableInPolyTime (fun p : RatTable × List ℚ =>
    let v := mulVec p.1 p.2
    rankOne p.1 1 (-(dot p.2 v)⁻¹) v v)
    (encProd RatTable.enc (encList encRat)) RatTable.enc := by
  polytime

example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ) :
    let v := mulVec (RowTable.ofMatrix A) (List.ofFn a)
    rankOne (RowTable.ofMatrix A) 1 (-(dot (List.ofFn a) v)⁻¹) v v =
      RowTable.ofMatrix (A + (-(a ⬝ᵥ (A *ᵥ a))⁻¹) • Matrix.vecMulVec (A *ᵥ a) (A *ᵥ a)) := by
  simp

end Client

example : mulVec ⟨2, 0, [[], []]⟩ [] = [0, 0] := by decide
example : mulVec ⟨0, 2, []⟩ [3, 5] = [] := by decide
example : mulVec ⟨2, 2, [[1/2], [3, 4, 5]]⟩ [6, 1/4, 17] = [3, 19] := by decide +kernel

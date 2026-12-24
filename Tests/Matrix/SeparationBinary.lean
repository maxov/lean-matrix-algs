import Algorithms.Matrix.Separation.Binary.Work
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Clients of the exact binary separator. All calls include the
construction and sweep of the augmented table. -/
namespace Tests.Matrix.SeparationBinary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.PSD.Binary
open scoped RatTable

#guard (search ⟨0,0,[]⟩).isNone
#guard (search ⟨2,2,[[0,0],[0,1]]⟩).isNone
#guard (search (RowTable.ofMatrix !![4,2;2,1])).isNone
#guard search (RowTable.ofMatrix !![4,2,2;2,1,3;2,3,1]) == some [-3/2,-1,4]
#guard search ⟨2,2,[[1/4,1],[1,1]]⟩ == some [-4,1]
-- Missing entries read as zero, and the upper triangle determines the search.
#guard search ⟨2,2,[[0,-2],[7]]⟩ == some [-1,-4]

section Client
attribute [local irreducible] search

example : ComputableInPolyTime (fun T : RatTable => (search T).isSome)
    RatTable.enc encBool := by polytime

example {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (sym : A.transpose = A) :
    (A.map (fun q => (q : ℝ))).PosSemidef ∨
    ∃ x : Fin n → ℚ, search (RowTable.ofMatrix A) = some (List.ofFn x) ∧
      dotProduct x (A.mulVec x) < 0 := by
  cases h : search (RowTable.ofMatrix A) with
  | none => exact .inl ((search_eq_none sym).mp h)
  | some v =>
    obtain ⟨x,rfl,neg⟩ := search_witness sym h
    exact .inr ⟨x,rfl,neg⟩

end Client
end Tests.Matrix.SeparationBinary

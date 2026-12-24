import Applications.SDP.Binary.Moments.Solve

/-! Degree and duplicate tests for Boolean moment generation. -/
namespace MomentTests
open MatrixAlgorithms.SDP.Moments MatrixAlgorithms.SDP.Moments.Binary

example : (level 3 1).length = 4 := by decide +kernel
example : (products (level 3 1)).length = 6 := by decide +kernel
example : (products (level 2 0)).length = 0 := by decide +kernel
example : (products (level 0 3)).length = 0 := by decide +kernel

private def repeated : Supports 2 := [∅,{0},{0},{1}]
example : (products repeated).length = 3 := by decide +kernel
example : (pairs (masks repeated)).length = 3 := by decide +kernel

example (k : ℕ) (c : Values (level 2 k) ℚ) :
    ∃ x, solve (level 2 k) c (1/32) = some x ∧
      Feasible (level 2 k) (MatrixAlgorithms.Ellipsoid.embed x) := by
  obtain ⟨x,h,hx,_⟩ := solve_spec (level 2 k) c (by norm_num : (0:ℚ) < 1/32)
  exact ⟨x,h,hx⟩

end MomentTests

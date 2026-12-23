import Algorithms.Solvers.Ellipsoid.Binary.Solve

/-! A separation oracle supplied uniformly for all dimensions. -/
namespace EllipsoidBinaryTests

open MatrixAlgorithms.Ellipsoid MatrixAlgorithms.Ellipsoid.Binary Turing.MultiTapeTM

/-- Separate the origin from the open halfspace with negative coordinate sum. -/
private def negativeSum (d : ℕ) : Oracle d := fun c =>
  if (List.ofFn c).sum < 0 then none else some (fun _ => 1)

private theorem negativeSum_cost : OraclePolyTime negativeSum encUnary := by
  refine ⟨fun d v => if v.sum < 0 then none else some (List.replicate d 1), ?_, ?_⟩
  · polytime
  · intro d z
    simp only [negativeSum]
    split
    · rfl
    · exact congrArg some (List.ext_getElem (by simp) (by simp))

example : ComputableInPolyTime
    (fun d => (solve (negativeSum d) 1 (iterations d 1)).map List.ofFn)
    encUnary (encSilentOption (encList encRat)) :=
  solve_iterations_polyTime .id' (.const 1) (.const 1) negativeSum_cost

example : solve (negativeSum 0) 1 1 = none := by decide +kernel
example : solve (negativeSum 1) 1 0 = none := by decide +kernel
example : solve (negativeSum 1) 1 1 = none := by decide +kernel
example : (solve (negativeSum 1) 1 2).map List.ofFn = some [-1/128] := by decide +kernel
example : (solve (negativeSum 1) 1 3).map List.ofFn = some [-1/128] := by decide +kernel

end EllipsoidBinaryTests

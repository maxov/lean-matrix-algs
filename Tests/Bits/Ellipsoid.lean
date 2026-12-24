import Algorithms.Solvers.Ellipsoid.Binary.Optimize
import Algorithms.Solvers.Ellipsoid.Binary.Normal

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

example : OraclePolyTime (d := fun d => d)
    (fun d p => optimize (negativeSum d) p 1 (iterations d 1)) encUnary :=
  negativeSum_cost.optimize .id' (.const 1) (iterations_polyTime .id' (.const 1))

example : (optimize (d := 1) (fun _ => none) (fun _ => 1) 1 2).map List.ofFn =
    some [1/128] := by decide +kernel

example : (optimize (d := 1) (fun _ => some 0) (fun _ => 1) 1 2).map List.ofFn =
    none := by decide +kernel

/-- The cost theorem also accounts for an optimizer invoked at every
query of a second ellipsoid loop. -/
example : OraclePolyTime (d := fun d => d)
    (fun d => separate (fun p => optimize (negativeSum d) p 1 (iterations d 1))
      (1/8) (iterations d 4)) encUnary := by
  have inner := negativeSum_cost.optimize .id' (.const 1) (iterations_polyTime .id' (.const 1))
  exact inner.separate .id' (.const (1/8)) (iterations_polyTime .id' (.const 4))

example : unit [] = [] := by decide +kernel
example : unit [0, 0] = [1, 1] := by decide +kernel
example : unit [1/2, -2] = [1/4, -1] := by decide +kernel

end EllipsoidBinaryTests

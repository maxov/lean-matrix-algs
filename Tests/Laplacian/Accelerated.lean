import Algorithms.Laplacian.Solve.Accelerated.Packed
import Mathlib.Tactic.FinCases

/-! One unit edge. Three right-hand sides including a zero row. The
diagonal preconditioner makes a single Chebyshev step exact on balanced
right-hand sides. All calls share scratch, including the zero row. -/
noncomputable section
namespace GraphAlgorithms.Elim.Accelerated.Checks
open MatrixAlgorithms MatrixAlgorithms.SparseFactor
open RAMLib Cslib.GenericRAM Cslib.GenericRAM.Algebraic

private def edge : Graph 2 1 := ⟨fun _ => 0,fun _ => 1,fun _ => 1,fun _ => by norm_num⟩
private def diagonal : Raw 2 2 := ⟨rfl,[],fun _ => 3⟩
private def input : Dense.Mat 3 2 := Matrix.of ![![4,-4], ![0,0], ![-2,2]]
private def output : Dense.Mat 3 2 := Matrix.of ![![2,-2], ![0,0], ![-1,1]]

private theorem result : applyRows edge diagonal (iterations 0) input = output := by
  ext i j
  change applyFactor edge diagonal 1 (input i) j = output i j
  rw [applyFactor, Chebyshev.solve_one, map_zero, sub_zero, zero_add]
  change (1+(1:ℝ)/3)⁻¹ * (2 * (input i j / 3)) = output i j
  fin_cases i <;> fin_cases j <;> norm_num [input,output]

example :
    let start := State.initList (M := real) (r := 32) (.inl 0) (packedInput edge diagonal 0 input)
    (∃ j, ExecutesSlice (M := real) 32 (packed.program 23) start
      (Dense.tableEnc.encode ⟨3,2,output⟩) j ∧ j ≤ 962) ∧
    ∀ fuel, Clock.Space (M := real) 32 (packed.program 23) fuel start 360 := by
  have run := (packed_run edge diagonal 0 input (by decide : packedWidth 2 1 3 0 0 ≤ 32)).2
  rw [result] at run
  exact run

example (G : Graph 0 0) (F : Raw 0 0) (B : Dense.Mat 1 0) (w : ℕ)
    (hw : packedWidth 0 0 1 F.ops.length 0 ≤ w) :
    ∃ j, ExecutesSlice w (packed.program 23) (.initList (.inl 0) (packedInput G F 0 B))
      (Dense.tableEnc.encode ⟨1,0,B⟩) j ∧ j ≤ tableCost 0 0 1 F.ops.length 0+21 := by
  have run := (packed_run G F 0 B hw).2.1
  rw [show applyRows G F (iterations 0) B = B by ext _ j; exact Fin.elim0 j] at run
  exact run

end GraphAlgorithms.Elim.Accelerated.Checks

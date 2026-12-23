import Algorithms.Machine.Parameters

/-! Compile a sequence whose length and instruction operands both vary.
This includes n = 0 and n = 1, when the body must be skipped. -/
noncomputable section
namespace RAMLib.Checks
open Parameters Online

private def input : Parameters.Context ℕ 1 := ⟨id, fun n _ => n⟩
private def body (_ i : ℕ) : Flat.Block 1 := .cpu (.op (.const 0 (.word i)))

example : Uniform input (fun n => Flat.Block.sequence (body n) 1 n.log2) := by
  have num : Parameters.Word input id := Word.arg 0 Growth.Polynomial.input
  exact Uniform.sequence body 1 num.log2 num.poly.log
    (.cpu (.word 0 ((Word.const 1).add num.log2.index)))

end RAMLib.Checks

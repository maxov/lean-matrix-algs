import Algorithms.Machine.Memory.Scratch
import Algorithms.Matrix.Vector.Scalar
import Algorithms.Machine.Algebraic.Literal

/-! Add a rational literal to the current scalar accumulator.
The right operand remains live for subsequent operations. -/
noncomputable section
namespace MatrixAlgorithms.Scalar
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel

def shift (c : ℚ) : Scalar (fun x _ => x+(c:ℝ)) where
  code := .seq (.op (.const 10 (.rational c))) (.op (.alu .add 8 ![8,10]))
  cost := 2
  correct := by
    refine ⟨rfl,?_⟩
    intro w d u v hu _
    have load := exec_rational (s := d) (dst := 10) w c
    have run := load.seq (exec_add (a := 8) (b := 10) (dst := 8) (x := u) (y := (c:ℝ))
      (by exact hu) rfl)
    exact ⟨_,run,rfl,Frame.scratch run.within _ (by rfl)⟩

end MatrixAlgorithms.Scalar

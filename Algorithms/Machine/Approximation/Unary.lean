import Algorithms.Machine.Approximation.Primitive
import Algorithms.Machine.Algebraic.Formula.Field

/-! Integrated power series as unary subroutines of the formula compiler. -/
noncomputable section
namespace RAMLib.Approximation.Series
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic RAMLib.Algebraic.Formula

def unary (fact : Bool) (q : ℚ) : Unary where
  eval := primitive (coefficient fact q)
  cost n := 10*n+12
  code := .seq (.op (.const 7 (.rational q))) <| .seq (program fact) (.op (.copy 0 8))
  spec := by
    intro w n x s arg len wide fit
    obtain ⟨t,h,val,l,mem⟩ := spec (s := s.set 7 (.inr (q:ℝ))) (x := x) (a := q)
      fact arg len rfl wide fit
    rw [show 10*n+12 = 1+((10*n+10)+1) by omega]
    exact ⟨_,(exec_rational w q).seq (h.seq (exec_realCopy val)),rfl,l,mem⟩

end RAMLib.Approximation.Series

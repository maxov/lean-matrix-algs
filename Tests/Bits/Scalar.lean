import Algorithms.Machine.Compilation.RAM.TestCode

/-! Fixed examples on the standard CSLib machine. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

example : tick^[17] (5,0,0) = (5,3,2) := by rw [tick_eq]

def ratio := scalarCode (Proc.fst Cell Cell) (Proc.snd Cell Cell) .div

theorem ratio_time :
    let input := encode (field ((2,0),2),field ((5,0),6))
    let n := total ratio.code input.length
    (compile ratio.code).ComputesInTimeAndSpace input (encode (field ((14,0),14))) n (3*(n+1)) := by
  exact ratio.computes _

example : compare .lt (field ((14,0),14)) (field (Q.ofNat 1)) = true := by
  norm_num [compare,Q.val,Q.num,Q.den,Q.ofNat,field]

end
end BitComplexity.Wire.RAM

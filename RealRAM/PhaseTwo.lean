import RealRAM.WireChecks
import RealRAM.FlatBalance
import RealRAM.ReadFootprint
import MatrixAlgorithms.Banked.DotAgreement
import RealRAM.RandomChecks
import RealRAM.BitTape
import MatrixAlgorithms.Banked.BitDot
import MatrixAlgorithms.Banked.Freivalds

namespace RealRAM.PhaseTwo
noncomputable section
open Rational
example : (Fraction.div ⟨2,3,by decide⟩ ⟨5,7,by decide⟩).den = 15 := by decide
example : Fraction.below ⟨2,3,by decide⟩ ⟨5,7,by decide⟩ = true := by decide
example : (Fraction.div ⟨2,3,by decide⟩ Fraction.zero).value = 0 := by
  rw [Fraction.value_div]
  simp [Fraction.zero,Fraction.value]

example : IntegerDot.dot (n := 0) 0 0 = 0 := by simp [IntegerDot.dot]
example : IntegerDot.dot (n := 2) ![2,-2] ![-3,-3] = 0 := by
  simp [IntegerDot.dot,Fin.sum_univ_two]

end
end RealRAM.PhaseTwo

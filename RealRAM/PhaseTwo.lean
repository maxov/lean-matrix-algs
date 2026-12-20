import RealRAM.WireChecks
import RealRAM.FlatBalance
import RealRAM.ReadFootprint
import MatrixAlgorithms.Banked.DotAgreement
import RealRAM.RandomChecks
import RealRAM.BitTape
import MatrixAlgorithms.Banked.BitDot
import MatrixAlgorithms.Banked.Freivalds
import RealRAM.Sampler
import MatrixAlgorithms.Banked.IntegerDot

namespace RealRAM.PhaseTwo
noncomputable section
open Random.Sample
example (s : Memory) (h : s.nat 0 0 = 1) (g : s.nat 0 1 = 0) :
    mass s none = 1 := by rw [failure (by decide : 0 < 1) h g,pow_zero]
example (s : Memory) (h : s.nat 0 0 = 1) (g : s.nat 0 1 = 1) :
    mass s (some 0) = 1 := by
  rw [successful (by decide : 0 < 1) h g _ (by decide)]
  norm_num [reject,width]
example (b : ℕ) : reject (2^b) = 0 := by
  simp [reject,width,Nat.clog_pow _ _ (by decide : 1 < 2)]

theorem three (s : Memory) (h : s.nat 0 0 = 3) (g : s.nat 0 1 = 2) :
    mass s none = 1/16 ∧ ∀ i < 3, mass s (some i) = 5/16 := by
  have w : width 3 = 2 := by
    apply le_antisymm ((Nat.clog_le_iff_le_pow (by decide)).mpr (by decide))
    exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) (y := 1)).mpr (by decide)
  constructor
  · rw [failure (by decide : 0 < 3) h g]
    norm_num [reject,w]
  intro i hi
  rw [successful (by decide : 0 < 3) h g _ hi]
  norm_num [reject,w]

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

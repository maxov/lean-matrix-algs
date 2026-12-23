import Applications.Cut.Nonuniform.Radius.Work

namespace SC.Radii
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
open MatrixAlgorithms.Dense

-- Repeated distances, a negative entry, and an exact factor-eight tie.
def sample : Square ℚ := ⟨3,Matrix.of ![![0,8,1],![7,8,64],![-2,4,0]]⟩
#guard answer sample == [1/4096,8/4096,64/4096]
#guard budget sample + 1 == 481
#guard answer ⟨0,0⟩ == []
#guard answer ⟨2,0⟩ == []

example : ∃ t, ExecutesSlice (M := Scores.Q) 8 (program.program 13)
    (.initList (.inl 0) ((squareEnc ℚ).encode sample))
    (Rational.vector.encode (answer sample)) t ∧ t ≤ 1189 := by
  have h := execute sample (w := 8) le_rfl (by decide +kernel)
  obtain ⟨t,run,le⟩ := h
  rw [time] at le
  refine ⟨_,run,le.trans ?_⟩
  have bound : (rationalScales sample.A).card ≤ 9 := card_le sample.A
  change 19+12*3^2+(rationalScales sample.A).card*(12*3^2+10) ≤ 1189
  omega

end SC.Radii

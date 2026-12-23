import Applications.Cut.Nonuniform.Weight.Work

namespace SC.WeightRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

#guard scaleWeight (17/29) == 22/29
#guard scaleWeight (1/4096) == 1/64
#guard scaleWeight 0 == 0

example : ∃ t, ExecutesSlice (M := Scores.Q) 8 (program.program 0)
    (.initList (.inl 0) (Rational.scalar.encode (17/29)))
    (Rational.scalar.encode (22/29)) t ∧ t ≤ 534 := by
  have h := execute (17/29) (w := 8) le_rfl
  rw [show scaleWeight (17/29) = 22/29 by decide +kernel,
    show 1+(cost (17/29)+1)+1 = 534 by decide +kernel] at h
  exact h

end SC.WeightRAM

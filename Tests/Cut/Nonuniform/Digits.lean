import Applications.Cut.Nonuniform.Digits.Work

namespace SC.Digits
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

#guard values 0 == []
#guard values (1/4) == [1/2]
#guard values (3/2) == [1/2,1/2,1]

example : ∃ t, ExecutesSlice (M := Scores.Q) 8 (program.program 0)
    (.initList (.inl 0) (Rational.scalar.encode (3/2)))
    (Rational.vector.encode [1/2,1/2,1]) t ∧ t ≤ 227 := by
  have h := execute (3/2) (w := 8) le_rfl (by decide +kernel)
  rw [show values (3/2) = [1/2,1/2,1] by decide +kernel] at h
  exact ⟨_,h.choose_spec.1,h.choose_spec.2.trans (by decide +kernel)⟩

end SC.Digits

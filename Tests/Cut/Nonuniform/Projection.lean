import Applications.Cut.Nonuniform.Projection.Work

namespace SC.Project
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

def sample : Input := ⟨2,2,![![1,2],![3,-1]],![false,true]⟩

#guard answer sample == [1,-4,0,13,13,0]
#guard answer ⟨0,1,fun _ _ => 0,fun _ => true⟩ == []
#guard answer ⟨2,0,fun _ _ => 0,fun _ => true⟩ == [0,0,0,0,0,0]

example : ∃ t, ExecutesSlice (M := Scores.Q) 8 (program.program 10)
    (.initList (.inl 0) (encoding.encode sample))
    (Rational.vector.encode [1,-4,0,13,13,0]) t ∧ t ≤ 251 := by
  have h := execute sample (w := 8) le_rfl (by decide)
  rwa [show answer sample = [1,-4,0,13,13,0] by decide +kernel,
    show budget sample+1 = 251 by decide] at h

end SC.Project

import SparsestCut.Nonuniform.Score.Work
import AlgorithmTests.NonuniformCut.Examples

namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic SC.Examples

-- Both orientations have the same ratio. Trial one also has a threshold tie.
def tied : Input := ⟨2,3,dem,dem,Matrix.of ![![-2,-1,1],![1,-1,-2]]⟩
#guard answer tied == [0,1,1]
#guard answer {tied with D := fun _ _ => 0} == [0,0,0]
#guard answer ⟨0,3,cap,dem,0⟩ == [0,0,0]
#guard answer ⟨2,0,fun _ _ => 0,fun _ _ => 0,0⟩ == []

example : ∃ k, ExecutesSlice (M := SC.Scores.Q) 48 (program.program 26)
    (.initList (.inl 0) (input.encode tied)) (Rational.vector.encode (answer tied)) k ∧
    k ≤ 1189 :=
  execute tied (by decide)

end SC.Scores

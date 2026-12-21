import SparsestCut.Nonuniform.Components.Work
import AlgorithmTests.NonuniformCut.Examples

namespace SC.Scores.Component
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic SC.Examples

-- A reverse edge reaches vertex one from zero. The connected path has no free cut.
def reverseEdge : Request := ⟨3,broken,dem⟩
#guard answer reverseEdge == [1,1,0]
#guard answer ⟨3,cap,dem⟩ == [0,0,0]
#guard answer ⟨0,fun _ _ => 0,fun _ _ => 0⟩ == []

-- Seed zero fails, and seeds one and two both qualify. Return the first success.
#guard answer ⟨3,fun _ _ => 0,fun i j => if i = 1 ∧ j = 2 then 1 else 0⟩ == [0,1,0]

example : ∃ k, ExecutesSlice (M := SC.Scores.Q) 16 (program.program 26)
    (.initList (.inl 0) (encoding.encode reverseEdge))
    (Rational.vector.encode (answer reverseEdge)) k ∧ k ≤ 2253 :=
  execute reverseEdge (by decide)

end SC.Scores.Component

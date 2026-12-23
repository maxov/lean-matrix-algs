import Applications.Cut.Nonuniform.Grid.Work

namespace SC.Compressed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

def long : Input := ⟨10^80,3,![0,0,10^80],![-2,3,100]⟩

-- Simultaneous entries split one ball's full weight. The third entry is too late.
#guard answer long == 1/2
#guard answer {long with m := 0} == 0
#guard answer ⟨0,0,fun i => i.elim0,fun i => i.elim0⟩ == 0
#guard answer ⟨4,3,![0,1,2],![0,1,2]⟩ == 5/8

example : ∃ z, ExecutesSlice (M := Scores.Q) 16 (program.program 0)
    (.initList (.inl 0) (encoding.encode long)) (Rational.scalar.encode (answer long)) z ∧
    z ≤ 221 :=
  execute long (by decide)

end SC.Compressed

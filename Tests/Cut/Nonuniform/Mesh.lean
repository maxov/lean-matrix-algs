import Applications.Cut.Nonuniform.Mesh.Work

namespace SC.MeshRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

def spread : Input :=
  ⟨3,0,1,![0,1,2],fun i j => if i = j then 0 else if i = 2 ∨ j = 2 then 4 else 1/10^80⟩

#guard mesh spread.d spread.r == 10^80+1
#guard answer spread == 1
#guard budget spread+1 == 12335
#guard answer {spread with r := 0} == 1
#guard answer {spread with r := -1} == 0

example : ∃ t, ExecutesSlice (M := Scores.Q) 32 (program.program 0)
    (.initList (.inl 0) (encoding.encode spread)) (Rational.scalar.encode (answer spread)) t ∧
    t ≤ budget spread+1 :=
  execute spread (by decide)

end SC.MeshRAM

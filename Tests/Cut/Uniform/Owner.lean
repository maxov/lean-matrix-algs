import Applications.Cut.Uniform.SparseTests.Owners.Work

namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

/-- Distinct owners, a loop and a half-covered edge. -/
def exampleTable : Input :=
  ⟨3,3,1,2,![0,1,1],![1,1,2],fun _ => ![some 0,some 1,none]⟩

theorem example_time :
    ∃ j, ExecutesSlice (M := real) 40 (program.program 18)
      (.initList (.inl 0) (enc.encode exampleTable))
      (outputEnc.encode ([0,3,4,1,2,4],[0,0,0,1,2,2])) j ∧ j ≤ 284 := by
  have h := fit exampleTable (w := 40) (by decide)
  have run := path.executesSlice (a := exampleTable) ⟨rfl,initial_slice _,h.2⟩
    ((by decide : program.size < 2^8).trans_le (Nat.pow_le_pow_right (by decide) h.1))
  have eq : result (pairs exampleTable) = ([0,3,4,1,2,4],[0,0,0,1,2,2]) := by decide
  rw [eq] at run
  exact run

end
end UniformCut.SparseTests.Owners

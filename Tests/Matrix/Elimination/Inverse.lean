import Algorithms.Matrix.Elimination.Inverse

namespace MatrixAlgorithms.Elimination
open MatrixAlgorithms.Dense Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w q p : ℕ} {s d t : D} {A X : Mat n n} {v : Vec n} {k : Fin n}

private theorem example_run (a : Square) (fit : lastCell a.n+3+scratch a.n < 2^8) :
    ExecutesSlice (M := real) 8 (invProgram.program 16) (.initList (.inl 0) (squareEnc.encode a))
      (squareEnc.encode (invert a)) (invTime a.n+17+1) := by
  have h : ready 8 a (initial (squareEnc.encode a)) :=
    ⟨rfl,table_slice.mp (initial_slice _),Nat.le_add_right _ _,fit⟩
  obtain ⟨t,run,out,_⟩ := compute h
  exact out.halt run (by decide)

example : ExecutesSlice (M := real) 8 (invProgram.program 16)
    (.initList (.inl 0) (squareEnc.encode ⟨0,0⟩)) [.inl 0,.inl 0,.inl 0] 36 :=
  example_run ⟨0,0⟩ (by decide)

example : ExecutesSlice (M := real) 8 (invProgram.program 16)
    (.initList (.inl 0) (squareEnc.encode ⟨1,0⟩)) [.inl 1,.inl 1,.inl 1,.inr 0] 130 := by
  have h := example_run ⟨1,0⟩ (by decide)
  have eq : invert (K := ℝ) ⟨1,0⟩ = ⟨1,0⟩ := by simp [invert]
  rw [eq] at h
  exact h

private def swap : Mat 2 2 := !![0,1;1,0]

example : ExecutesSlice (M := real) 8 (invProgram.program 16)
    (.initList (.inl 0) (squareEnc.encode ⟨2,swap⟩))
    [.inl 2,.inl 2,.inl 4,.inr 0,.inr 1,.inr 1,.inr 0] 558 := by
  have h := example_run ⟨2,swap⟩ (by decide)
  have eq : swap⁻¹ = swap := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [swap,Matrix.mul_apply,Fin.sum_univ_two]
  rw [show invert ⟨2,swap⟩ = ⟨2,swap⟩ from congrArg (Square.mk 2) eq] at h
  exact h

end
end MatrixAlgorithms.Elimination

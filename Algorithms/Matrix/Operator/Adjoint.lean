import Algorithms.Matrix.Operator.Family

/-! Transpose multiplication using the forward matrix's coordinate storage.
Set up the two index pointers in reverse order at no extra cost. -/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
open scoped Matrix
noncomputable section

def swapIndices : Block :=
  .seq (.op (.copy 3 7)) (.seq (.op (.copy 7 5)) (.op (.copy 5 3)))

def adjointCode : Block := .seq (setupView true) COO.product

theorem adjoint_direct {m n z : ℕ} (A : COO n m z) :
    Implements adjointCode (COO.triplesEnc.encode A.triples) A.matrixᵀ.mulVecLin
      (fun _ => 4*m+16*z+15) := by
  rw [← COO.matrix_swap]
  exact view_spec true A.swap

/-- Keep the existing allowance for operator plans. -/
theorem adjoint_spec {m n z : ℕ} (A : COO n m z) :
    Implements adjointCode (COO.triplesEnc.encode A.triples) A.matrixᵀ.mulVecLin
      (fun _ => 4*m+16*z+18) := by
  intro w p q u s x h sp data vec
  obtain ⟨t,run,rest⟩ := adjoint_direct A h sp data vec
  exact ⟨t,run.mono (by dsimp; omega),rest⟩

def triplesTranspose : Family (fun m n => Entries n m) where
  cells a := triples.cells a
  inj := fun h => triples.inj h
  action a := a.2.matrixᵀ.mulVecLin
  cost {m _} a _ := 4*m + 16*a.1 + 18
  code := adjointCode
  correct a := adjoint_spec a.2

end
end MatrixAlgorithms.Operator

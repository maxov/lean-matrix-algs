import Algorithms.Matrix.Operator.Family

/-! Transpose multiplication using the forward matrix's coordinate storage.
Only the two index pointers are exchanged, in three instructions. -/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
open scoped Matrix
noncomputable section

def swapIndices : Block :=
  .seq (.op (.copy 3 7)) (.seq (.op (.copy 7 5)) (.op (.copy 5 3)))

def adjointCode : Block := .seq sparseSetup (.seq swapIndices COO.product)

theorem adjoint_spec {m n z : ℕ} (A : COO n m z) :
    Implements adjointCode (COO.triplesEnc.encode A.triples) A.matrixᵀ.mulVecLin
      (fun _ => 4*m+16*z+18) := by
  intro w p q u s x h sp data vec
  obtain ⟨ha,hx,room⟩ := sp
  rw [COO.triples_length] at ha
  obtain ⟨len,mat⟩ := COO.unpack_arrays data
  obtain ⟨d,start,ptr,cur,nr,mem⟩ := sparseSetup_spec h len ha (by omega) room
  have row : p+1+z ≤ u := by unfold COO.height COO.weights COO.columns at ha; omega
  have col : p+COO.columns z+z ≤ u := by unfold COO.height COO.weights at ha; omega
  have val : p+COO.weights z+z ≤ u := by unfold COO.height at ha; omega
  let e := ((d.set 3 (.inl (p+1))).set 7 (.inl (p+COO.columns z))).set 5 (.inl (p+1))
  have swap : Exec w swapIndices d e 3 := by
    unfold swapIndices
    refine thenDo 2 (exec_copy ptr.rows (by omega)) <|
      thenDo 1 (exec_copy (n := p+COO.columns z) (by exact ptr.cols) (by omega))
        (exec_copy (n := p+1) rfl (by omega))
  have points : COO.Pointers e z (p+COO.columns z) (p+1) (p+COO.weights z) q u :=
    ⟨⟨ptr.one,ptr.len⟩,rfl,rfl,ptr.weights,ptr.vec,ptr.dest⟩
  have arr : COO.Arrays e (p+1) (p+COO.columns z) (p+COO.weights z) A :=
    ⟨fun i => (congrFun mem _).trans (mat.row i),fun i => (congrFun mem _).trans (mat.col i),
      fun i => (congrFun mem _).trans (mat.weight i)⟩
  obtain ⟨t,run,confined,out,_,frame⟩ := COO.product_spec (x := x) points cur nr arr.swap
    (fun i => (congrFun mem _).trans (vec i)) col row val hx room
  have exec := start.within.seq (swap.within.seq run.within)
  rw [COO.matrix_swap] at out
  exact ⟨_,exec.mono (by dsimp; omega),AtOps.seq start.within (WritesIn.read rfl)
    (AtOps.seq swap.within (WritesIn.read rfl) confined),out,
    preserves exec (show saves adjointCode from by decide),
    fun i hi => (frame.mem i (by simp; omega)).trans (congrFun mem i)⟩

def triplesTranspose : Family (fun m n => Entries n m) where
  cells a := triples.cells a
  inj := fun h => triples.inj h
  action a := a.2.matrixᵀ.mulVecLin
  cost {m _} a _ := 4*m + 16*a.1 + 18
  code := adjointCode
  correct a := adjoint_spec a.2

end
end MatrixAlgorithms.Operator

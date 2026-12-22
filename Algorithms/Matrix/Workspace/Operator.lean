import Algorithms.Matrix.Operator.Adjoint
import Algorithms.Matrix.Workspace.Memory

/-! Apply any certified rectangular operator to a resident input vector. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

def applyOp (p q : Slot) (i j k : Page) (body : Block) : Program :=
  invokeWith [(0,32),(1,33),(14,p),(2,q),(7,slot i),(5,slot j),(4,slot k)] body

theorem apply_spec {body : Block} {A : Vec n →ₗ[ℝ] Vec m} {cost : Vec n → ℕ}
    (op : Operator.Implements body l A cost)
    (h : Ready w a s) (rows : get s p = .inl m) (cols : get s q = .inl n)
    (mat : Packed a s i l) (vec : Stored a s j x) (size : m < a)
    (left : i < k) (right : j < k) :
    ∃ t, ExecWithin w (applyOp p q i j k body) s t (7+cost x) ∧
      Stored a t k (A x) ∧ Changed a s t k := by
  apply write_spec h (by simp only [List.map_cons,List.map_nil]; decide) size
  intro d mem setup
  simp only [List.map_cons,List.map_nil,List.cons.injEq,h.zero,h.one,h.ptr,rows,cols] at setup
  obtain ⟨zero,one,row,col,data,src,dest,_⟩ := setup
  have := apart a left
  have := apart a right
  have := mat.size
  have := vec.size
  have := h.room k
  obtain ⟨e,run,_,out,_,rest⟩ := op (x := x) ⟨⟨one,col⟩,zero,row,data,src,dest⟩
    (show Operator.Space w m n (base a i) (base a j) (base a k) l from
      ⟨by omega,by omega,by omega⟩) (by rw [mem]; exact mat.data)
    (fun z => (congrFun mem _).trans (vec.data z))
  exact ⟨_,run,out,rest⟩

theorem sparse_spec {A : COO m n z} {y : Vec m}
    (h : Ready w a s) (rows : get s p = .inl m) (cols : get s q = .inl n)
    (mat : Packed a s i (COO.triplesEnc.encode A.triples)) (vec : Stored a s j x) (size : m < a)
    (left : i < k) (right : j < k) (eq : A.matrix.mulVec x = y) :
    ∃ t, ExecWithin w (applyOp p q i j k Operator.sparse) s t (7+(4*m+16*z+15)) ∧
      Stored a t k y ∧ Changed a s t k := by
  subst y
  exact apply_spec (Operator.sparse_spec A) h rows cols mat vec size left right

/-- Read the same page in the opposite direction, with the same cost
as a forward application of the transposed matrix. -/
theorem adjoint_spec {A : COO n m z} {y : Vec m}
    (h : Ready w a s) (rows : get s p = .inl m) (cols : get s q = .inl n)
    (mat : Packed a s i (COO.triplesEnc.encode A.triples)) (vec : Stored a s j x) (size : m < a)
    (left : i < k) (right : j < k) (eq : A.matrix.transpose.mulVec x = y) :
    ∃ t, ExecWithin w (applyOp p q i j k Operator.adjointCode) s t (7+(4*m+16*z+15)) ∧
      Stored a t k y ∧ Changed a s t k := by
  subst y
  exact apply_spec (Operator.adjoint_direct A) h rows cols mat vec size left right

end
end MatrixAlgorithms.Workspace

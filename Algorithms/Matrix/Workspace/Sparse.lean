import Algorithms.Matrix.Sparse.Theory.Compress
import Algorithms.Matrix.Workspace.Operator
import Algorithms.Matrix.Workspace.Reserved

/-! A resident sparse matrix may use any order of the coordinates.
The number of stored triples controls the running time. The represented
matrix controls both products, even with repeated coordinates. -/
namespace MatrixAlgorithms.Workspace
open Cslib.GenericRAM
noncomputable section
variable {a m n z w : ℕ} {s t : Machine} {i j k : Page} {p q : Slot} {x : Vec n} {y : Vec m}

def SparsePage (a : ℕ) (s : Machine) (i : Page) (A : COO m n z) :=
  ∃ B : COO m n z, B.matrix = A.matrix ∧ Packed a s i (COO.triplesEnc.encode B.triples)

theorem SparsePage.ofPacked {A : COO m n z} (h : Packed a s i (COO.triplesEnc.encode A.triples)) :
    SparsePage a s i A := ⟨A,rfl,h⟩

theorem SparsePage.reordered {A : COO m n z} (π : Equiv.Perm (Fin z))
    (h : Packed a s i (COO.triplesEnc.encode (A.retain π).triples)) :
    SparsePage a s i A :=
  ⟨_,A.retain_matrix π.injective (fun r _ => π.surjective r),h⟩

theorem SparsePage.keep {A : COO m n z} (h : SparsePage a s i A)
    (f : ∀ {l}, Packed a s i l → Packed a t i l) : SparsePage a t i A := by
  obtain ⟨B,eq,r⟩ := h
  exact ⟨B,eq,f r⟩

theorem Reserved.sparse {A : COO m n z} (e : Reserved a s t p j) (h : SparsePage a s i A)
    (lt : i < j) : SparsePage a t i A := h.keep fun r => e.packed r lt

theorem SparsePage.forward {A : COO m n z} (mat : SparsePage a s i A)
    (h : Ready w a s) (rows : get s p = .inl m) (cols : get s q = .inl n)
    (vec : Stored a s j x) (size : m < a)
    (left : i < k) (right : j < k) (eq : A.matrix.mulVec x = y) :
    ∃ t, ExecWithin w (applyOp p q i j k Operator.sparse) s t (7+(4*m+16*z+15)) ∧
      Stored a t k y ∧ Changed a s t k := by
  obtain ⟨B,same,rep⟩ := mat
  exact sparse_spec (A := B) h rows cols rep vec size left right (by rwa [same])

theorem SparsePage.adjoint {A : COO n m z} (mat : SparsePage a s i A)
    (h : Ready w a s) (rows : get s p = .inl m) (cols : get s q = .inl n)
    (vec : Stored a s j x) (size : m < a)
    (left : i < k) (right : j < k) (eq : A.matrix.transpose.mulVec x = y) :
    ∃ t, ExecWithin w (applyOp p q i j k Operator.adjointCode) s t (7+(4*m+16*z+15)) ∧
      Stored a t k y ∧ Changed a s t k := by
  obtain ⟨B,same,rep⟩ := mat
  exact adjoint_spec (A := B) h rows cols rep vec size left right (by rwa [same])

end
end MatrixAlgorithms.Workspace

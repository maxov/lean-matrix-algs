import Algorithms.Solvers.Preconditioning.Input
import Algorithms.Matrix.Workspace.Fit

/-! Word validity of the shared two-operator input. Only the operator
representations and the iteration count need individual validity proofs. -/
noncomputable section
namespace MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator

variable {F G : Shape} (A : Storage F) (B : Storage G) (z : Input F G) {w : ℕ}

theorem vector_valid {n : ℕ} (v : Vec n) (hw : n < 2^w) :
    Record.Valid w (vectorEnc.encode (List.ofFn v)) := by
  rw [vector_cells]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact decide_eq_true hw
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hx
  rfl

theorem input_fits (room : extent A B z < 2^w) (count : z.k < 2^w)
    (ha : Record.Valid w (A.cells z.a)) (hd : Record.Valid w (B.cells z.d)) :
    InputFits w ((enc A B).encode z) := by
  have h : z.n+1+1+z.n+1+(A.cells z.a).length+3+(B.cells z.d).length < 2^w := room
  constructor
  · rw [length]
    exact room.le
  rw [layout]
  change Record.Valid w ((vectorEnc.encode (List.ofFn z.x) ++
      (vectorEnc.encode (List.ofFn z.b) ++ cellsEnc.encode (A.cells z.a))) ++
      (.inr z.rate :: .inl z.k :: .inl (B.cells z.d).length :: B.cells z.d))
  rw [cells_encode]
  refine Record.Valid.append
    ((vector_valid z.x (by omega)).append ((vector_valid z.b (by omega)).append ?_)) ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact decide_eq_true (show (A.cells z.a).length < 2^w by omega)
    exact ha _ hx
  intro x hx
  simp only [List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hx
  · rfl
  · exact decide_eq_true count
  · exact decide_eq_true (show (B.cells z.d).length < 2^w by omega)
  exact hd _ hx

end MatrixAlgorithms.Preconditioned

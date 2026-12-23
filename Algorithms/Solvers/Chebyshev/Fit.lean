import Algorithms.Solvers.Chebyshev.Sparse
import Algorithms.Matrix.Workspace.Fit

/-! Input validity at the advertised word width, including the sparse
indices, operator lengths, and all vector headers. -/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM.Problem
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator

variable {F G : Shape} (A : Family F) (B : Family G) (z : Problem F G) {w : ℕ}

private theorem vector_valid {n : ℕ} (v : Vec n) (hw : n < 2^w) :
    Record.Valid w (vectorEnc.encode (List.ofFn v)) := by
  rw [vector_cells]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact decide_eq_true hw
  obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hx
  rfl

theorem input_fits (room : limit A B z.raw < 2^w)
    (ha : Record.Valid w (A.cells z.a)) (hd : Record.Valid w (B.cells z.d)) :
    InputFits w ((encoding A B).encode z) := by
  change InputFits w ((enc A B).encode z.raw ++ [.inr z.ε])
  have h : z.n+1+1+z.n+1+(A.cells z.a).length+3+
      (B.cells z.d).length+1+3*z.n < 2^w := room
  constructor
  · rw [List.length_append,length,List.length_singleton]
    unfold limit at room
    omega
  rw [layout,Preconditioned.layout]
  change Record.Valid w ((((vectorEnc.encode (List.ofFn z.x) ++
      (vectorEnc.encode (List.ofFn z.b) ++ cellsEnc.encode (A.cells z.a))) ++
      (.inr z.lower :: .inl 0 :: .inl (B.cells z.d).length :: B.cells z.d)) ++
      [.inr z.upper]) ++ [.inr z.ε])
  rw [cells_encode]
  refine Record.Valid.append (Record.Valid.append (Record.Valid.append
    ((vector_valid z.x (by omega)).append ((vector_valid z.b (by omega)).append ?_)) ?_) ?_) ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact decide_eq_true (show (A.cells z.a).length < 2^w by omega)
    exact ha _ hx
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | rfl | hx
    · rfl
    · exact decide_eq_true (Nat.two_pow_pos _)
    · exact decide_eq_true (show (B.cells z.d).length < 2^w by omega)
    exact hd _ hx
  all_goals simp [Record.Valid,admissible]

theorem sparse_fits (z : Sparse) (hw : Cslib.WordRAM.logWidth 8 (z.n+z.a.1+1) ≤ w) :
    InputFits w ((encoding triples diagonal).encode z) := by
  have enough := (space_of_width hw).2
  have hn : z.n < 2^w := by omega
  exact input_fits triples diagonal z ((sparse_room z).trans_lt (by omega))
    (Workspace.triples_valid z.a.2 hn hn (by omega)) (vector_valid z.d.values hn)

theorem factored_fits (z : Factored)
    (hw : Cslib.WordRAM.logWidth 8 (z.n+z.a.1+z.d.ops.length+1) ≤ w) :
    InputFits w ((encoding triples SparseFactor.family).encode z) := by
  have enough := (space_of_width hw).2
  have hn : z.n < 2^w := by omega
  refine input_fits triples SparseFactor.family z ((factored_room z).trans_lt (by omega))
    (Workspace.triples_valid z.a.2 hn hn (by omega)) ?_
  exact (Workspace.triples_valid (SparseFactor.entries z.d.ops) hn hn (by omega)).append
    (vector_valid z.d.pivot hn)

end MatrixAlgorithms.Chebyshev.RAM.Problem

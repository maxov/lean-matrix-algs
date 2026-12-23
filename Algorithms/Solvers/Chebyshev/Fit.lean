import Algorithms.Solvers.Chebyshev.Sparse
import Algorithms.Solvers.Preconditioning.Fit

/-! Input validity at the advertised word width, including the sparse
indices, operator lengths, and all vector headers. -/
noncomputable section
namespace MatrixAlgorithms.Chebyshev.RAM.Problem
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator

variable {F G : Shape} (A : Family F) (B : Family G) (z : Problem F G) {w : ℕ}

open Preconditioned (vector_valid)

theorem input_fits (room : limit A B z.raw < 2^w)
    (ha : Record.Valid w (A.cells z.a)) (hd : Record.Valid w (B.cells z.d)) :
    InputFits w ((encoding A B).encode z) := by
  change InputFits w ((enc A B).encode z.raw ++ [.inr z.ε])
  constructor
  · rw [List.length_append,length,List.length_singleton]
    unfold limit at room
    omega
  rw [layout]
  have fit : Preconditioned.extent A B z.raw.problem < 2^w := by
    unfold limit extent at room
    omega
  have valid := Preconditioned.input_fits A.toStorage B.toStorage z.raw.problem
    fit (Nat.two_pow_pos _) ha hd
  exact ((show Record.Valid w _ from valid.2).append
    (by simp [Record.Valid,admissible])).append (by simp [Record.Valid,admissible])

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

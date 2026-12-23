import Algorithms.Graph.Incidence.Encode
import Algorithms.Laplacian.Solve.Refinement.Input

/-! Materialize a shifted problem from resident columns. Both
diagonal and right-hand side may change between calls. -/
noncomputable section
namespace GraphAlgorithms.Refinement
open MatrixAlgorithms Kernel Encode RAMLib RAMLib.Algebraic Record.Prefix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w lo hi : ℕ} {s : D} {a : Problem}

structure Columns where
  row : ℕ
  col : ℕ
  weight : ℕ
  shift : ℕ
  rhs : ℕ

namespace Columns
variable {u : Columns}

structure Stored (u : Columns) (a : Problem) (s : D) : Prop where
  rows : Indices s u.row a.G.src
  cols : Indices s u.col a.G.dst
  weights : Holds s u.weight a.G.weight
  diagonal : Holds s u.shift a.x
  target : Holds s u.rhs a.b

structure Before (u : Columns) (n m lo : ℕ) : Prop where
  rows : u.row+m ≤ lo
  cols : u.col+m ≤ lo
  weights : u.weight+m ≤ lo
  diagonal : u.shift+n ≤ lo
  target : u.rhs+n ≤ lo

def write (u : Columns) (n m bits : ℕ) : Code real 7 :=
  .seq (.seq (.seq (Edges.encode m u.row u.col u.weight)
    (column u.shift n)) (column u.rhs n)) (word bits)

theorem write_spec (input : u.Stored a s) (safe : u.Before a.n a.m lo)
    (wide : hi < 2^w) (space : lo ≤ hi) (fit : a.bits < 2^w) :
    Writes (localData s) w lo hi (u.write a.n a.m a.bits) (enc.encode a)
      (21*a.m+14*a.n+48) := by
  have dim := safe.diagonal
  have graph := Edges.encode_spec (G := a.G) wide space (by omega)
    safe.rows safe.cols safe.weights input.rows input.cols input.weights
  have shift := Encode.vector wide space safe.diagonal input.diagonal
  have rhs := Encode.vector wide space safe.target input.target
  rw [show 21*a.m+14*a.n+48 = 21*a.m+27+(3+(7*a.n+6))+(3+(7*a.n+6))+3 by omega]
  exact ((graph.seq shift).seq rhs).seq (word_spec wide fit)

end Columns
end GraphAlgorithms.Refinement

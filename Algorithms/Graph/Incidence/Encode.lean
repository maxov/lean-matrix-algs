import Algorithms.Graph.Incidence.Layout
import Algorithms.Matrix.Indexed.Encode

/-! Rebuild a graph encoding from independent columns, including
the common case of replacing the weights on a fixed edge set. -/
noncomputable section
namespace GraphAlgorithms.Edges
open MatrixAlgorithms Kernel Encode RAMLib RAMLib.Algebraic Record.Prefix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r c p w lo hi : ℕ} {s : D} {G : Graph n m}

def encode (m r c p : ℕ) : Code real 7 :=
  .seq (column r m) (.seq (column c m) (column p m))

theorem encode_spec (wide : hi < 2^w) (space : lo ≤ hi) (dim : n < 2^w)
    (hr : r+m ≤ lo) (hc : c+m ≤ lo) (hp : p+m ≤ lo)
    (rows : Indices s r G.src) (cols : Indices s c G.dst) (weights : Holds s p G.weight) :
    Writes (localData s) w lo hi (encode m r c p) G.cells (21*m+27) := by
  have src := Encode.index wide space hr dim rows
  have dst := Encode.index wide space hc dim cols
  have val := Encode.vector wide space hp weights
  rw [show 21*m+27 = 3+(7*m+6)+(3+(7*m+6)+(3+(7*m+6))) by omega]
  exact src.seq (dst.seq val)

end GraphAlgorithms.Edges

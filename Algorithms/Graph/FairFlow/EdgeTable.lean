import Algorithms.Graph.Congestion.Theory.Indexed
import Algorithms.Graph.FairFlow.Theory.Sweep
import Algorithms.Graph.Incidence.Transpose
import Algorithms.Matrix.Workspace.Operator

/-! Both directions of the incidence map read a single graph page.
The caller supplies one coordinate per edge, including loops. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms MatrixAlgorithms.Workspace
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] {G : Network V E}
    {w a : ℕ} {s : Machine} {p q : Slot} {i j k : Page}

theorem gradient_spec {d : V → ℝ}
    (h : Workspace.Ready w a s) (edges : get s p = .inl (Fintype.card E))
    (vertices : get s q = .inl (Fintype.card V))
    (mat : Packed a s i G.indexed.cells) (vec : Stored a s j (COO.flatten d))
    (size : Fintype.card E < a) (left : i < k) (right : j < k) :
    ∃ t, ExecWithin w (applyOp p q i j k Edges.incidence.code) s t
      (7+(14*Fintype.card E+11)) ∧
      Stored a t k (COO.flatten (G.gradient d)) ∧ Changed a s t k := by
  rw [show COO.flatten (G.gradient d) = G.indexed.incidence.mulVecLin (COO.flatten d)
    from (G.indexed_gradient d).symm]
  exact apply_spec (Edges.incidence_spec G.indexed) h edges vertices mat vec size left right

theorem net_spec [DecidableEq V] {f : E → ℝ}
    (h : Workspace.Ready w a s) (vertices : get s p = .inl (Fintype.card V))
    (edges : get s q = .inl (Fintype.card E))
    (mat : Packed a s i G.indexed.cells) (vec : Stored a s j (COO.flatten f))
    (size : Fintype.card V < a) (left : i < k) (right : j < k) :
    ∃ t, ExecWithin w (applyOp p q i j k Edges.transpose.code) s t
      (7+(4*Fintype.card V+23*Fintype.card E+18)) ∧
      Stored a t k (COO.flatten (G.net f)) ∧ Changed a s t k := by
  rw [← G.indexed_net]
  exact apply_spec (Edges.transpose_spec G.indexed) h vertices edges mat vec size left right

end GraphAlgorithms.Congestion.Network

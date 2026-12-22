import Algorithms.Foundations.Sequence.Suborder
import Algorithms.Graph.Congestion.SplitRegion

/-! Stable coordinates for compact real columns and membership flags. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset RAMLib.Sequence
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} [Fintype V] [DecidableEq V]

def regionOrder (A : Finset V) := suborder (Fintype.equivFin V).symm A

def column (A : Finset V) (f : V → ℝ) : Cells :=
  List.ofFn (fun i => .inr (f (regionOrder A i)))

theorem column_eq (A : Finset V) (f : V → ℝ) :
    column A f = (vertexOrder A).map (fun x => .inr (f x)) :=
  suborder_map (Fintype.equivFin V).symm A (fun x => Sum.inr (f x))

theorem column_length (A : Finset V) (f : V → ℝ) : (column A f).length = A.card := by
  simp [column]

def flags (A W : Finset V) := column A (fun v => if v ∈ W then 1 else 0)

end GraphAlgorithms.Congestion.Network.Traversal

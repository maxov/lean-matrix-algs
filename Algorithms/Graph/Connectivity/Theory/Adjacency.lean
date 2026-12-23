import Algorithms.Foundations.Sequence.Numbering
import Algorithms.Graph.Congestion.Theory.Flow

/-! Group the two orientations of every edge by their starting vertex. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset RAMLib.Sequence
variable {V E : Type} (G : Network V E)

def parent (a : E × Bool) := if a.2 then G.src a.1 else G.dst a.1
def child (a : E × Bool) := if a.2 then G.dst a.1 else G.src a.1

variable [DecidableEq V] [Fintype V] [Fintype E]

def adjacency := Buckets.group G.parent (pairedOrder E)

theorem adjacency_spec : (∀ v a, a ∈ G.adjacency v ↔ G.parent a = v) ∧
    ∑ v, (G.adjacency v).length = 2*Fintype.card E := by
  classical
  refine ⟨Buckets.group_complete (pairedOrder_nodup _) pairedOrder_mem _,?_⟩
  simpa [adjacency,Buckets.length_group_complete (pairedOrder_nodup _) pairedOrder_mem,mul_comm] using sum_fiberwise univ G.parent (fun _ => (1:ℕ))

end GraphAlgorithms.Congestion.Network

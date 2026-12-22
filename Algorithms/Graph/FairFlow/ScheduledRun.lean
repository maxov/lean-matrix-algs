import Algorithms.Graph.FairFlow.BuildProgram
import Algorithms.Graph.FairFlow.Theory.Proposal

/-! Run the fair solver with the precision and iteration counts used
by the hierarchy. The caller supplies the acceptance threshold. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms.Order MatrixAlgorithms.COO
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
  {G : Network V E} {b : ℕ}

def ScheduledRun {I J : Type} [Fintype I] [Fintype J] (G : Network V E) (C : I → Finset V)
    (o : Layered C J) (N b : ℕ) (s t : V) :=
  let L := capacityBits b
  let Y := inverseLimit b
  ∀ a, Balance.LayoutRun G C o N b (fairWidth b) (iterations L (qualityLimit b) Y)
    L (stages L Y) s t (1/(precision L Y : ℝ)) a

theorem Dimensions.scheduledRun {I J : Type} [Fintype I] [Fintype J]
    {C : I → Finset V} {N : ℕ} {s t : V} {o : Layered C J}
    (dim : G.Dimensions C N) (pos : 0 < b) (room : 16*N < 2^fairWidth b)
    (size : (Balance.ownerCells C s o).length < Balance.stride N)
    (depth : Fintype.card J ≤ b+2) (ne : s ≠ t) : G.ScheduledRun C o N b s t := by
  have yp : 0 < inverseLimit b := by unfold inverseLimit; positivity
  exact Balance.layout_program dim (by unfold fairWidth; omega) room size depth ne
    (by unfold precision; positivity) _ _ _

end GraphAlgorithms.Congestion.Network

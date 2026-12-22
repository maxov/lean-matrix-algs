import Algorithms.Graph.FairFlow.BuildRows
import Algorithms.Graph.FairFlow.TableMask

/-! Absorb the per-level table construction in the existing traversal
budget. The additive term also covers levels with no vertices. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Network V E}
    {b q w m a H endAt : ℕ} {order : Fin m ≃ E} {game : Block}
local notation "N" => Fintype.card V
local notation "top" => Incidences.limit a N m

def tablePrice (b H : ℕ) := H+160*(b+1)

theorem tableCost_le (n m b H : ℕ) :
    tableCost n m b H ≤ graphCost n m b (tablePrice b H) := by
  unfold tableCost graphCost preparedCost totalCost
  apply Nat.add_le_add_left
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add_right
  unfold levelCost tablePrice testTime cutTime depth
  ring_nf
  omega

theorem TableMask.buildRows (h : TableMask G order b q a w H endAt game)
    (limit : bound (top+N+N) N b+3 ≤ endAt) (room : testLimit endAt b N < 2^w) :
    BuildRows G order b q a w (tablePrice b H) (testLimit endAt b N) (fromTables endAt game) := by
  intro tape z p measured data input edges count sep wide
  obtain ⟨t,go,out⟩ := h.fromTable measured data input edges count sep wide limit room
  exact ⟨t,go.mono (tableCost_le ..),out⟩

end GraphAlgorithms.Congestion.Network.Traversal

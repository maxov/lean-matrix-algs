import Algorithms.Graph.FairFlow.BuildInput

/-! When every level has one potential owner per vertex, the number
of tests bounds the storage needed for the owner table, including
the source singleton and the sentinel on each row. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms.COO
variable {V E I J : Type} [Fintype V] [Fintype E] [Fintype I] [Fintype J]
    {G : Network V E} {C : I → Finset V} {N : ℕ}

theorem Dimensions.owner_space (d : G.Dimensions C N) (s : V) (o : Layered C J)
    (rows : Fintype.card I = Fintype.card J * Fintype.card V) :
    (Balance.ownerCells C s o).length < Balance.stride N := by
  have pos := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨s⟩)
  have le := Nat.le_mul_of_pos_right (Fintype.card J) pos
  have n := d.vertices
  have r := d.rows
  rw [Balance.owner_length,Balance.stride,Nat.succ_mul,Nat.mul_succ]
  omega

end GraphAlgorithms.Congestion.Network

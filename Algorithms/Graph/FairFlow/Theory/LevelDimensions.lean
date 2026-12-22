import Algorithms.Graph.FairFlow.Theory.Dimensions

/-! The number of row memberships plus the number of edges bounds
every dimension of a solver given complete partition rows. This
quantity can be computed before allocating the solver pages. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.LevelOrder
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (ps : List (V → V))

def records (n m k : ℕ) := k*n+m

theorem entries : testEntries (tests ps) = ps.length * Fintype.card V :=
  (Equiv.sum_comp (decode V ps.length) (fun i => (testsAt ps i).card)).trans (testsAt_entries ps)

theorem dimensions (pos : 0 < Fintype.card V) (len : 0 < ps.length) :
    G.Dimensions (tests ps) (records (Fintype.card V) (Fintype.card E) ps.length) := by
  have n := Nat.le_mul_of_pos_left (Fintype.card V) len
  rw [records]
  refine ⟨by omega,by omega,?_,?_,by omega⟩
  · rw [Fintype.card_prod,Fintype.card_fin]
    omega
  rw [entries]
  omega

end GraphAlgorithms.Congestion.Network.LevelOrder

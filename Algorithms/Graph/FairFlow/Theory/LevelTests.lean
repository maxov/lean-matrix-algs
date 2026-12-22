import Algorithms.Graph.Congestion.Theory.Partition
import Algorithms.Graph.FairFlow.Theory.RowOrder

/-! Number the block tests by level and vertex. The permutation converts
the fair solver's row order into a direct index in the partition table. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
def testsAt {V : Type} [DecidableEq V] [Fintype V] (ps : List (V → V)) (i : Fin ps.length × V) := block (ps.get i.1) i.2

namespace LevelOrder
variable {V : Type} [Fintype V] [DecidableEq V]

def order (n : ℕ) := (testOrder (Fin n)).trans (finCongr (Fintype.card_fin n))

theorem order_list (n : ℕ) :
    List.ofFn (order n).symm = (univ : Finset (Fin n)).toList.reverse := by
  rw [← testOrder_list,List.ofFn_congr (Fintype.card_fin n) (testOrder (Fin n)).symm]
  rfl

def physical (V : Type) [Fintype V] (n : ℕ) :
    Fin n × V ≃ Fin (Fintype.card (Fin n × V)) :=
  ((Equiv.prodCongr (Equiv.refl (Fin n)) (Fintype.equivFin V)).trans finProdFinEquiv).trans
    (finCongr (by rw [Fintype.card_prod,Fintype.card_fin]))

def decode (V : Type) [Fintype V] (n : ℕ) : Equiv.Perm (Fin n × V) :=
  (testOrder _).trans (physical V n).symm

omit [DecidableEq V] in
theorem number {n : ℕ} (l : Fin n) (v : V) :
    testNumber ((decode V n).symm (l,v)) = (Fintype.equivFin V v).val + Fintype.card V*l.val := by
  change (testOrder _ ((decode V n).symm (l,v))).val = _
  rw [decode,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rfl

def tests (ps : List (V → V)) := testsAt ps ∘ decode V ps.length

end LevelOrder
end GraphAlgorithms.Congestion.Network

import Algorithms.Foundations.Sequence.PrefixOrder
import Algorithms.Graph.Congestion.EngineExtent
import Algorithms.Graph.FairFlow.RegionalStream

/-! Use the ordinary portion of the solver's enumeration at the
front of the forest tables. Unused vertices and edges still have
valid addresses, even when the region is empty. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Traversal Extractor Finset RAMLib.Sequence
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E) (A : Finset V)
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "ord" => Equiv.symm (Fintype.equivFin E)

def forestLayout :=
  Extractor.layout (pathWidth V) (prefixOrder (regionOrder A)).toEmbedding
    (prefixOrder (ordinaryKeys_spec G A).order).toEmbedding

def leafBase (n b : ℕ) := 6*(b*n)+1

def nodeBase (n b : ℕ) := 32*b*n+8*n+24*b^2+72*b+50

theorem forest_id (v : V) (hv : v ∈ A) :
    (forestLayout G A).id v = leafBase N (pathWidth V)+2*localIndex A v := by
  change leafBase N (pathWidth V)+2*(0*N+(prefixOrder (regionOrder A) v).val) = _
  rw [prefixOrder_at _ hv,zero_mul,zero_add,localIndex,dite_eq_left hv]

theorem forest_mem (v : V) :
    (forestLayout G A).id v < leafBase N (pathWidth V)+2*A.card ↔ v ∈ A := by
  have mem := prefixOrder_mem (regionOrder A) v
  have := Fintype.card_coe A
  change leafBase N (pathWidth V)+2*(0*N+(prefixOrder (regionOrder A) v).val) < _ ↔ _
  rw [← mem]
  omega

theorem forest_slot {i : ℕ} {e : E} (pos : (ordinaryKeys G A)[i]? = some e) :
    (forestLayout G A).slot e = nodeBase N (pathWidth V)+3*i := by
  have index := (ordinaryKeys_spec G A).prefix_address pos
  have eq : (forestLayout G A).slot e+3*M+N =
      (forestLayout G A).scratch+3*(prefixOrder (ordinaryKeys_spec G A).order e).val := by
    unfold forestLayout Extractor.layout
    dsimp only [Function.Embedding.coeFn_mk,Equiv.coe_toEmbedding]
    omega
  rw [index,forestLayout,workspace] at eq
  unfold forestLayout nodeBase
  omega

end GraphAlgorithms.Congestion.Network.Regional

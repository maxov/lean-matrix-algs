import Algorithms.Graph.FairFlow.Theory.Proposal

/-! The regional solver and the diffusion stream share the same
indices for ordinary vertices. Three consecutive keys name the hubs. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] {U : Finset V}
namespace Traversal

def selection (A : Finset V) (i : Fin (Fintype.card ↥A)) :=
  Fintype.equivFin V (regionOrder A i)

def localIndex (A : Finset V) (v : V) :=
  if hv : v ∈ A then ((regionOrder A).symm ⟨v,hv⟩).val else A.card

theorem localIndex_at (i : Fin (Fintype.card ↥U)) :
    localIndex U (regionOrder U i) = i.val := by
  simp [localIndex,(regionOrder U i).property]

theorem localIndex_lt {v : V} (h : v ∈ U) : localIndex U v < U.card := by
  rw [localIndex,dite_eq_left h]
  simpa using ((regionOrder U).symm ⟨v,h⟩).isLt

end Traversal

namespace Regional
open Traversal

def address (U : Finset V) : V ⊕ Option Bool → ℕ :=
  Sum.elim (localIndex U) fun i => U.card+(hubIndex i).val

theorem key (v : ↥(retained U)) :
    (Fintype.equivFin _ (vertices U v)).val = address U v := by
  simp only [vertices,orderPerm,Equiv.symm_trans_apply,Equiv.apply_symm_apply]
  rcases v with ⟨v|j,h⟩
  · have hv : v ∈ U := by simpa [retained] using h
    have eq := leaf_address (regionOrder U) ((regionOrder U).symm ⟨v,hv⟩)
    rw [Equiv.apply_symm_apply] at eq
    simpa only [leaf,address,Sum.elim_inl,localIndex,dite_eq_left hv] using eq
  simpa only [hub,address,Sum.elim_inr,Fintype.card_coe] using hub_address (regionOrder U) j

end Regional
end GraphAlgorithms.Congestion.Network

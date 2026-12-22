import Algorithms.Graph.FairFlow.Theory.LocalFamilies
import Algorithms.Graph.FairFlow.Theory.Dimensions

/-! Regional partitions have one row per retained vertex and level,
including the three hubs. The added storage is linear in the depth. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] {G : Network V E}
    {U : Finset V} {k N : ℕ} {K : ℝ} (o : Fin k ≃ ↥U) {ps : List (V → V)}
    {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}

def parts (ps : List (V → V)) :=
  (concreteLevels (Fintype.equivFin V) id ps).map (label o)

theorem parts_length : (parts o ps).length = ps.length+1 := by
  rw [parts,List.length_map,← (concreteLevels_same _ _ _).length_eq,levels_length]

theorem controls_parts (h : G.Ready U c nn ps K N) :
    (G.compact U c nn).Controls (testsAt (parts o ps)) K := by
  apply (controls o h).cover
  rintro ⟨j,v⟩
  refine ⟨(⟨j.val,by simp [parts]⟩,v),?_⟩
  simp [testsAt,parts,rows]

def space (N depth : ℕ) := N+3*(depth+1)

theorem dimensions (h : G.Ready U c nn ps K N) :
    (G.compact U c nn).Dimensions (testsAt (parts o ps)) (space N ps.length) := by
  have size := h.size
  rw [memberships_eq,levels_length] at size
  have dim := h.dimensions
  have rows : (parts o ps).length * Fintype.card ↥(retained U) ≤ space N ps.length := by
    rw [parts_length,retained_card,Nat.mul_add,Nat.mul_comm _ 3,space]
    omega
  have le : N ≤ space N ps.length := Nat.le_add_right ..
  exact ⟨dim.vertices.trans le,dim.edges.trans le,by rw [Fintype.card_prod,Fintype.card_fin]; exact rows,
    by rw [testsAt_entries]; exact rows,dim.pos.trans_le le⟩

end GraphAlgorithms.Congestion.Network.Regional

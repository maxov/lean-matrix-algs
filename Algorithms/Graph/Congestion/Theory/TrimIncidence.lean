import Algorithms.Graph.Congestion.Theory.Compatibility
import Algorithms.Graph.Congestion.Theory.Adjacency

/-! The remaining vertices can measure their trimming supply from
the original incidence lists. Edges leaving the region do not count. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)
    {A R : Finset V} {v : V}

theorem incident_induced (sub : R ⊆ A) (hv : v ∈ A \ R) :
    (G.induced A).incident R v = G.incident R v := by
  apply sum_congr rfl
  intro e _
  obtain ⟨inside,away⟩ := mem_sdiff.mp hv
  by_cases both : G.src e ∈ A ∧ G.dst e ∈ A
  · simp [induced,both,column]
  by_cases s : G.src e = v
  · have no : G.dst e ∉ R := fun h => both ⟨s.symm ▸ inside,sub h⟩
    simp [induced,s,no,away,label_eq]
  by_cases t : G.dst e = v
  · have no : G.src e ∉ R := fun h => both ⟨sub h,t.symm ▸ inside⟩
    simp [induced,t,no,away,label_eq]
  simp [induced,column,s,t]

theorem trimSupply_incident (sub : R ⊆ A) (v : V) :
    G.trimSupply A R v = (if v ∈ A \ R then 1 else 0) * G.incident R v := by
  by_cases hv : v ∈ A \ R
  · rw [trimSupply,ite_eq_left hv,ite_eq_left hv,one_mul,G.incident_induced sub hv]
  rw [trimSupply,ite_eq_right hv,ite_eq_right hv,zero_mul]

theorem supply_eq {W : Finset V} (sub : W ⊆ A) :
    G.trimSupply A (A \ W) = fun v => (if v ∈ W then 1 else 0) * G.incident (A \ W) v := by
  funext v
  rw [G.trimSupply_incident sdiff_subset,Finset.sdiff_sdiff_eq_self sub]

end GraphAlgorithms.Congestion.Network

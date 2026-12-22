import Algorithms.Graph.Congestion.Theory.Repair

/-! Relating two induced instances. Removing R before the fair cut
keeps every edge of the surviving flow in the required induced graph. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

omit [Fintype E] in
theorem induced_inter {W U : Finset V} (sub : W ⊆ U) :
    (G.induced U).induced W = G.induced W := by
  have eq : ((G.induced U).induced W).cap = (G.induced W).cap := by
    ext e
    by_cases h : G.src e ∈ W ∧ G.dst e ∈ W
    · simp [induced,h,sub h.1,sub h.2]
    simp [induced,h]
  unfold induced at *
  congr

theorem induced_cut_eq (A S : Finset V) :
    (G.induced A).cut (S ∩ A) = (G.induced A).cut S := by
  apply sum_congr rfl
  intro e _
  by_cases h : G.src e ∈ A ∧ G.dst e ∈ A
  · simp [induced,cross,h.1,h.2]
  simp [induced,h]

theorem restricted_cut (A R B : Finset V) :
    (G.induced A).cut (R ∪ B) =
      (G.induced (A \ R)).cut B + ∑ v ∈ (A \ R) \ B, G.trimSupply A R v := by
  have eq : (∑ v ∈ (A \ R) \ B, G.trimSupply A R v) =
      ∑ v ∈ (A \ R) \ B, (G.induced A).incident R v :=
    sum_congr rfl fun v hv => ite_eq_left (mem_sdiff.mp hv).1
  rw [eq,incident,degree_sum,cut,cut,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [induced,cross,label_eq,mem_union,mem_sdiff,decide_eq_decide]
  by_cases h : G.src e ∈ A <;> by_cases k : G.dst e ∈ A <;>
    by_cases s : G.src e ∈ R <;> by_cases t : G.dst e ∈ R <;>
    simp [h,k,s,t] <;> split_ifs <;> simp_all

theorem restricted_degree (A R B : Finset V) {v : V} (h : v ∈ (A \ R) \ B) :
    (G.induced A).incident (R ∪ B) v =
      G.trimSupply A R v + (G.induced (A \ R)).incident B v := by
  rw [trimSupply,ite_eq_left (mem_sdiff.mp h).1]
  simp only [incident,degree,← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  obtain ⟨⟨ha,hr⟩,hb⟩ := show (v ∈ A ∧ v ∉ R) ∧ v ∉ B by simpa using h
  by_cases x : G.src e = v <;> by_cases y : G.dst e = v <;>
    simp [induced,column,label_eq,x,y,ha,hr,hb] <;> split_ifs <;> grind

theorem shrink_root (P : V → V) (A R : Finset V) {v : V} (h : v ∈ A \ R) :
    G.rootWeight P (A \ R) v ≤ G.rootWeight P A v + G.trimSupply A R v := by
  rw [trimSupply,ite_eq_left h]
  simp only [rootWeight,incident,degree,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  obtain ⟨ha,hr⟩ := mem_sdiff.mp h
  have := G.nonneg e
  by_cases x : G.src e = v <;> by_cases y : G.dst e = v <;>
    simp [induced,column,refine_eq,label_eq,x,y,ha,hr] <;> split_ifs <;> grind

end GraphAlgorithms.Congestion.Network

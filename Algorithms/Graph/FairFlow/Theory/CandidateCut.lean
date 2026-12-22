import Algorithms.Graph.FairFlow.Theory.Hierarchy

/-! Identify the output of the trim call on the event where validation
accepts. The padded cut contains no leaf outside the compact graph. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {b : ℕ} {ps : List (V → V)} {A U : Finset V}
    {c : Option Bool → V → ℝ}

theorem candidate_leaves {nn : ∀ i v, v ∈ U → 0 ≤ c i v} :
    leaves (G.candidate b ps U c nn).1 ⊆ U := by
  intro v hv
  rw [mem_leaves,candidate] at hv
  obtain ⟨i,_,eq⟩ := mem_image.mp hv
  have inside := i.property
  rw [show i.val = .inl v from eq] at inside
  simpa [retained] using inside

theorem ComputedVisit.trim_candidate (h : G.ComputedVisit b ps A) (pos : 0 < b) (R : Finset V) :
    letI : FairRoutine V E := computedRoutine b
    let T := G.pruned ps b A R
    let caps := G.trimSpokes (last id ps) A T (1/(4*2)) (conductance b) (conductance b/16)
    ∀ nn, G.trim ps b A R = expanded A T (G.candidate b ps (A \ T) caps nn).1 := by
  let _ : FairRoutine V E := computedRoutine b
  intro T caps nn
  have hp := (parameters pos 1).1
  rw [trim,dite_eq_left hp,trimAt]
  have eq := (h.2 R nn).2 (by norm_num) (by norm_num)
  simp only [FairRoutine.solve] at eq ⊢
  rw [eq]

end GraphAlgorithms.Congestion.Network

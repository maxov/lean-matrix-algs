import Algorithms.Graph.Connectivity.Theory.Kruskal
import Algorithms.Graph.Connectivity.Theory.Bottleneck
import Algorithms.Graph.Congestion.Theory.Indexed

/-! The indexed scan agrees with the bottleneck and strict component
of the abstract network, for any physical ordering within ties. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Kruskal Finset
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (G : Network V E) {xs : List (Fin (Fintype.card E))}
local notation "vnum" => Fintype.equivFin V
local notation "enumE" => Fintype.equivFin E

theorem indexed_threshold {t : ℝ} {S : Finset V} (h : G.Bottleneck t S)
    (pos : ∀ e, 0 < G.cap e) (sort : Descending G.indexed xs) (all : ∀ e, e ∈ xs) :
    (sweep G.indexed 0 xs).level = t := by
  apply threshold G.indexed (fun i => (vnum).symm i ∈ S) sort all (fun i => pos ((enumE).symm i))
  · obtain ⟨a,ha⟩ := h.nonempty
    obtain ⟨b,hb⟩ : ∃ b, b ∉ S := by
      by_contra! no
      exact h.proper (eq_univ_of_forall no)
    exact ⟨vnum a,vnum b,by simpa,by simpa⟩
  · intro i hi
    simp only [indexed,indexedBy,Equiv.symm_apply_apply]
    exact Classical.byContradiction fun no => hi.not_ge (h.upper _ no)
  intro P stable i j
  have same := h.connected (P ∘ vnum) (fun e he => by
    simpa only [indexed,indexedBy,Equiv.symm_apply_apply,Function.comp_apply] using
      stable (enumE e) (by simpa only [indexed,indexedBy,Equiv.symm_apply_apply]))
    ((vnum).symm i) ((vnum).symm j)
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using same

theorem indexed_component (t : ℝ) (r : V) (all : ∀ e, e ∈ xs) (i : Fin (Fintype.card V)) :
    let d := (sweep G.indexed t xs).sets
    d.rep i = d.rep (vnum r) ↔ (vnum).symm i ∈ G.componentAbove r t := by
  intro d
  obtain ⟨seed,stable,least⟩ := G.componentAbove_spec r t
  constructor
  · intro eq
    have resp := respects G.indexed t (fun j => (vnum).symm j ∈ G.componentAbove r t)
      (fun e hi => by
        simp only [indexed,indexedBy,Equiv.symm_apply_apply]
        exact stable _ hi) xs
    exact (resp i (vnum r) eq).mpr (by simpa)
  intro inside
  have move (e : E) (he : t < G.cap e) : d.rep (vnum (G.src e)) = d.rep (vnum (G.dst e)) := by
    simpa only [indexed,indexedBy,Equiv.symm_apply_apply,d] using
      closed G.indexed t all (enumE e) (by simpa only [indexed,indexedBy,Equiv.symm_apply_apply])
  have eq := (least (fun j => d.rep (vnum j) = d.rep (vnum r))
    (fun e he => by rw [move e he]) _ inside).mp rfl
  simpa only [Equiv.apply_symm_apply] using eq

end GraphAlgorithms.Congestion.Network

import Algorithms.Graph.Congestion.Theory.Bounds

/-! Vertex and edge accounting for recursive subinstances. Each vertex
pays for its own record and the records of its incident edges. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (G : Network V E)

def records (v : V) : ℕ := 1 + ∑ e, ((if G.src e = v then 1 else 0) +
  (if G.dst e = v then 1 else 0))

def regionSize (A : Finset V) := ∑ v ∈ A, G.records v

omit [Fintype V] in
theorem region_size (A : Finset V) : G.regionSize A =
    A.card + (univ.filter fun e => G.src e ∈ A).card + (univ.filter fun e => G.dst e ∈ A).card := by
  unfold regionSize records
  rw [sum_add_distrib,sum_comm]
  simp [sum_add_distrib,sum_boole,add_assoc]

theorem records_total : ∑ v, G.records v = Fintype.card V + 2*Fintype.card E := by
  simpa [regionSize,two_mul,add_assoc] using G.region_size univ

omit [Fintype V] in
theorem region_mono {U A : Finset V} (sub : U ⊆ A) : G.regionSize U ≤ G.regionSize A :=
  sum_le_sum_of_subset sub

omit [Fintype V] in
theorem induced_size (A : Finset V) :
    A.card + (live (G.induced A).cap).card ≤ G.regionSize A := by
  have sub : live (G.induced A).cap ⊆ univ.filter fun e => G.src e ∈ A := by
    intro e he
    rw [mem_live] at he
    simp only [mem_filter,mem_univ,true_and]
    by_contra h
    simp [induced,h] at he
  rw [region_size]
  exact Nat.le_add_right _ _ |>.trans' (Nat.add_le_add_left (card_le_card sub) _)

omit [Fintype V] in
theorem entry_limit (A : Finset V) : G.entryLimit A ≤ 4 * G.regionSize A := by
  unfold entryLimit
  have := G.induced_size A
  omega

theorem attach_size (A : Finset V) (c : Option Bool → V → ℝ) (nn : ∀ i v, v ∈ A → 0 ≤ c i v) :
    (live (G.attach A c nn).cap).card ≤ 3 * G.regionSize A := by
  classical
  let old := live (G.induced A).cap
  let extra := (univ : Finset (Option Bool)) ×ˢ A
  have sub : live (G.attach A c nn).cap ⊆ old.image Sum.inl ∪ extra.image Sum.inr := by
    rintro (e|⟨i,v⟩) h
    · exact mem_union_left _ (mem_image_of_mem _ (show e ∈ old from (mem_live _ _).mpr
        ((mem_live (G.attach A c nn).cap (.inl e)).mp h)))
    have hv : v ∈ A := by
      by_contra bad
      simp [live,attach,bad] at h
    exact mem_union_right _ (mem_image_of_mem _ (show (i,v) ∈ extra by simp [extra,hv]))
  have count : extra.card = 3*A.card := by simp [extra]
  apply (card_le_card sub).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  rw [count]
  have h : A.card + old.card ≤ G.regionSize A := G.induced_size A
  omega

end GraphAlgorithms.Congestion.Network

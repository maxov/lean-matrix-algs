import Algorithms.Graph.Congestion.Theory.Forest

/-! Reference semantics of a path query. Follow the unique outgoing
tree edge, recording its sign. The fuel bounds the number of fresh
vertices and is independent of any height witness. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (f : E → ℝ) (F : Finset E)

def first? {I : Type} (A : Finset I) := A.toList.head?

theorem first_none {I : Type} {A : Finset I} (h : first? A = none) : A = ∅ := by
  simpa [first?] using h

theorem first_mem {I : Type} {A : Finset I} {i : I} (h : first? A = some i) : i ∈ A := by
  exact mem_toList.mp (List.mem_of_mem_head? h)

def leaving (s : V) := F.filter (fun e => G.tailAt f e = s)

def walkForest : ℕ → V → (E → ℝ) → V × (E → ℝ)
  | 0,v,g => (v,g)
  | k+1,v,g => match first? (G.leaving f F v) with
    | none => (v,g)
    | some e =>
      let a : ℝ := if 0 < f e then 1 else -1
      walkForest k (G.headAt f e) (g + fun i => if i = e then a else 0)

def query (s : V) := G.walkForest f F (Fintype.card V) s 0

variable {G f F}

theorem Forest.query (h : G.Forest f F) (s : V) :
    let (t,g) := G.query f F s
    G.follows f F s t ∧ G.root f F t ∧ (∃ A, G.Along f s t A g) ∧ live g ⊆ F := by
  obtain ⟨d,dec⟩ := h.height
  suffices ∀ k v A g, G.follows f F s v → G.Along f s v A g → live g ⊆ F →
      (∀ x ∈ A, d v ≤ d x) → Fintype.card V < A.card + k →
      let (t,j) := G.walkForest f F k v g
      G.follows f F s t ∧ G.root f F t ∧ (∃ B, G.Along f s t B j) ∧ live j ⊆ F by
    exact this _ _ _ _ .refl .start (by simp [live]) (by simp) (by simp)
  intro k
  induction k with
  | zero =>
    intro v A g reach path sub rank size
    have := A.card_le_univ
    omega
  | succ k ih =>
    intro v A g reach path sub rank size
    rw [walkForest]
    cases eq : first? (G.leaving f F v) with
    | none =>
      refine ⟨reach,?_,⟨_,path⟩,sub⟩
      intro i hi atV
      have m : i ∈ G.leaving f F v := mem_filter.mpr ⟨hi,atV⟩
      rw [first_none eq] at m
      exact notMem_empty _ m
    | some e =>
      obtain ⟨m,tail⟩ := mem_filter.mp (first_mem eq)
      subst v
      have fresh : G.headAt f e ∉ A := fun x => (dec e m).not_ge (rank _ x)
      apply ih _ (insert (G.headAt f e) A) _ (reach.tail ⟨e,m,rfl,rfl⟩)
      · apply Along.step path e _ fresh
        have ne := (mem_live _ _).mp (h.sub m)
        rcases lt_or_gt_of_ne ne with a|a
        · exact .inr (by simp [headAt,tailAt,a.not_gt,a])
        exact .inl (by simp [headAt,tailAt,a])
      · intro i hi
        by_cases ne : i = e
        · rwa [ne]
        exact sub ((mem_live _ _).mpr (by simpa [ne] using hi))
      · intro x mx
        rcases mem_insert.mp mx with rfl|a
        · exact le_rfl
        exact (dec _ m).le.trans (rank x a)
      rw [card_insert_of_notMem fresh]
      omega

end GraphAlgorithms.Congestion.Network

import Algorithms.Graph.Congestion.Theory.Prune

/-! Enumeration of laminar tests for a hierarchy and accounting for
the vertices selected by the source reduction. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset
variable {V E : Type}

theorem levels_finer (P : V → V) (ps : List (V → V)) :
    (levels P ps).Pairwise Finer := by
  induction ps generalizing P with
  | nil => simp [levels]
  | cons Q qs ih =>
    rw [levels,List.pairwise_cons]
    refine ⟨?_,ih Q⟩
    intro R hr x y eq
    have e : common Q qs x = common Q qs y := ((refine_eq _ _ x y).mp eq).2
    cases qs with
    | nil =>
      simp [levels] at hr
      subst R
      exact e
    | cons U us =>
      rw [levels,List.mem_cons] at hr
      rcases hr with rfl | h
      · exact e
      exact (List.pairwise_cons.mp (show
        (common Q (U::us) :: levels U us).Pairwise Finer from ih Q)).1 R h x y e

variable [DecidableEq V] [Fintype V]

/-- Largest levels first. Empty and repeated parts are harmless. -/
def clusters (ps : List (V → V)) :=
  ps.reverse.flatMap fun P => univ.toList.map (block P)

theorem block_nested {P Q : V → V} (h : Finer P Q) (x y : V) :
    Nested (block Q y) (block P x) := by
  by_cases both : Disjoint (block Q y) (block P x)
  · exact .inr both
  rw [disjoint_left] at both
  push Not at both
  obtain ⟨z,hz,h'⟩ := both
  refine .inl fun v hv => mem_block.mpr ?_
  exact (h v z ((mem_block.mp hv).trans (mem_block.mp h').symm)).trans (mem_block.mp hz)

theorem clusters_nested (P : V → V) (ps : List (V → V)) :
    (clusters (levels P ps)).Pairwise Nested := by
  rw [clusters,List.pairwise_flatMap]
  constructor
  · intro Q _
    rw [List.pairwise_map,List.pairwise_iff_get]
    exact fun _ _ _ => block_nested (fun _ _ h => h) _ _
  rw [List.pairwise_reverse]
  apply (levels_finer P ps).imp
  intro Q R h C hc D hd
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hd
  exact block_nested h y x

theorem mem_clusters {ps : List (V → V)} {C : Finset V} :
    C ∈ clusters ps ↔ ∃ P ∈ ps, ∃ x, block P x = C := by
  simp [clusters]

namespace Network
variable (G : Network V E) [Fintype E]

def budget (w u : V → ℝ) (D : Finset V) :=
  G.outstanding w D univ + G.cut D + ∑ v ∈ D, u v

/-- Each pruned test pays for the new boundary and an arbitrary
nonnegative vertex charge u. -/
theorem prune_budget (w u : V → ℝ) (hu : ∀ v, 0 ≤ u v) (K : ℝ)
    (cs : List (Finset V)) (cost : ∀ C ∈ cs, ∑ v ∈ C, u v ≤ (K-3) * G.cut C)
    (D : Finset V) :
    G.budget w u (cs.foldl (G.pruneStep w K) D) ≤ G.budget w u D := by
  induction cs generalizing D with
  | nil => exact le_rfl
  | cons C cs ih =>
    rw [List.foldl_cons]
    refine (ih (fun T ht => cost T (by simp [ht])) _).trans ?_
    unfold pruneStep
    split
    · exact le_rfl
    next bad =>
      have union := sum_union_inter (s₁ := D) (s₂ := C) (f := u)
      have nn : 0 ≤ ∑ v ∈ D ∩ C, u v := sum_nonneg fun v _ => hu v
      unfold budget
      linarith [G.cut_union D C,G.decrease w D (subset_univ C),cost C (by simp)]

def prune (w : V → ℝ) (K : ℝ) (ps : List (V → V)) :=
  (clusters ps).foldl (G.pruneStep w K) ∅

theorem prune_total (w u : V → ℝ) (hu : ∀ v, 0 ≤ u v) (K : ℝ)
    (ps : List (V → V)) (cost : ∀ P ∈ ps, ∀ x, ∑ v ∈ block P x, u v ≤ (K-3) * G.cut (block P x)) :
    let D := G.prune w K ps
    (∑ v, G.remaining w D v) + G.cut D + (∑ v ∈ D, u v) ≤ ∑ v, w v := by
  let D := G.prune w K ps
  have h : G.budget w u D ≤ G.budget w u ∅ := by
    apply G.prune_budget w u hu K (clusters ps)
    intro C hc
    obtain ⟨P,hp,x,rfl⟩ := mem_clusters.mp hc
    exact cost P hp x
  have z : G.budget w u ∅ = ∑ v, w v := by simp [budget,outstanding,cut,cross]
  rw [z,budget] at h
  have rem := G.remaining_le w D univ
  rw [cut_univ] at rem
  dsimp only
  change (∑ v, G.remaining w D v) + G.cut D + _ ≤ _
  linarith

theorem prune_bound (w : V → ℝ) {K : ℝ} (hk : 2 ≤ K)
    {P R : V → V} {ps : List (V → V)} (hr : R ∈ levels P ps) (x : V) :
    let D := G.prune w K (levels P ps)
    ∑ v ∈ block R x, G.remaining w D v ≤ (K+1) * G.cut (block R x) := by
  let D := G.prune w K (levels P ps)
  have h := G.prune_tests w ∅ hk (clusters_nested P ps) (block R x)
    (mem_clusters.mpr ⟨R,hr,x,rfl⟩)
  refine (G.remaining_le w D _).trans ?_
  rw [add_mul,one_mul]
  exact add_le_add_left h _

end Network
end GraphAlgorithms.Congestion

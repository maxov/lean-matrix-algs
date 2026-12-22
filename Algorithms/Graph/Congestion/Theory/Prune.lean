import Algorithms.Graph.Congestion.Theory.Compatibility

/-! Source reduction for trimming. Visit laminar tests from large to
small. A test with too much outstanding supply is moved to the source
side. Supply on its new boundary is retained, and the decrease pays
for the removed volume. -/

noncomputable section
namespace GraphAlgorithms.Congestion
open Finset
variable {V E : Type} [DecidableEq V]

def Nested (S T : Finset V) := T ⊆ S ∨ Disjoint S T

namespace Network
variable [Fintype E] (G : Network V E)

theorem cut_union (S T : Finset V) : G.cut (S ∪ T) ≤ G.cut S + G.cut T := by
  unfold cut
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (G.nonneg e)
  simp only [cross,mem_union]
  split_ifs <;> grind

theorem cut_decompose (S T : Finset V) :
    G.cut (S ∩ T) + G.cut (S ∪ T) ≤ G.cut S + 2 * G.cut T := by
  unfold cut
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [← mul_assoc,← add_mul,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (G.nonneg e)
  simp only [cross,mem_union,mem_inter]
  split_ifs <;> grind

/-- Outstanding supply inside a test, accounting for the portion already
removed. D is the current set of vertices moved to the source side. -/
def outstanding (w : V → ℝ) (D C : Finset V) :=
  (∑ v ∈ C \ D, w v) + G.cut (D ∩ C)

def pruneStep (w : V → ℝ) (K : ℝ) (D C : Finset V) :=
  if G.outstanding w D C ≤ K * G.cut C then D else D ∪ C

theorem decrease (w : V → ℝ) (D : Finset V) {C S : Finset V} (h : C ⊆ S) :
    G.outstanding w (D ∪ C) S + G.outstanding w D C ≤
      G.outstanding w D S + 2 * G.cut C := by
  have sub : C \ D ⊆ S \ D := sdiff_subset_sdiff h (Subset.refl _)
  have eq : (S \ D) \ (C \ D) = S \ (D ∪ C) := by ext; simp; tauto
  have part := sum_sdiff (f := w) sub
  rw [eq] at part
  have cu := G.cut_decompose (D ∩ S) C
  rw [show D ∩ S ∩ C = D ∩ C by ext; simp; grind,
    show D ∩ S ∪ C = (D ∪ C) ∩ S by ext; simp; grind] at cu
  unfold outstanding
  linarith

variable {G} {w : V → ℝ} {K : ℝ} {C S : Finset V}

theorem prune_mono (G : Network V E) (w : V → ℝ) (D : Finset V)
    (k : 2 ≤ K) (h : Nested S C) :
    G.outstanding w (G.pruneStep w K D C) S ≤ G.outstanding w D S := by
  unfold pruneStep
  split
  · exact le_rfl
  next bad =>
    rcases h with sub | dis
    · linarith [G.decrease w D sub,mul_le_mul_of_nonneg_right k (G.cut_nonneg C)]
    have hh := disjoint_left.mp dis
    unfold outstanding
    rw [show S \ (D ∪ C) = S \ D by ext; simp; grind,
      show (D ∪ C) ∩ S = D ∩ S by ext; simp; grind]

theorem prune_preserve (G : Network V E) (w : V → ℝ) (D : Finset V)
    (k : 2 ≤ K) {cs : List (Finset V)} (h : ∀ T ∈ cs, Nested S T) :
    G.outstanding w (cs.foldl (G.pruneStep w K) D) S ≤ G.outstanding w D S := by
  induction cs generalizing D with
  | nil => exact le_rfl
  | cons T ts ih =>
    rw [List.foldl_cons]
    exact (ih _ fun U hu => h U (by simp [hu])).trans (G.prune_mono w D k (h T (by simp)))

theorem prune_tests (G : Network V E) (w : V → ℝ) (D : Finset V)
    (k : 2 ≤ K) {cs : List (Finset V)} (ord : cs.Pairwise Nested) :
    ∀ T ∈ cs, G.outstanding w (cs.foldl (G.pruneStep w K) D) T ≤ K * G.cut T := by
  induction cs generalizing D with
  | nil => simp
  | cons T ts ih =>
    obtain ⟨h,tail⟩ := List.pairwise_cons.mp ord
    rw [List.foldl_cons]
    intro U hu
    rcases List.mem_cons.mp hu with rfl | ht
    · refine (G.prune_preserve w _ k h).trans ?_
      unfold pruneStep
      split
      · assumption
      unfold outstanding
      rw [show U \ (D ∪ U) = ∅ by ext; simp; tauto,show (D ∪ U) ∩ U = U by ext; simp,
        sum_empty,zero_add]
      exact le_mul_of_one_le_left (G.cut_nonneg _) (by linarith)
    exact ih _ tail U ht

/-- Residual supply after pruning, including edges to the removed region. -/
def remaining (G : Network V E) (w : V → ℝ) (D : Finset V) (v : V) :=
  if v ∈ D then 0 else w v + G.incident D v

theorem remaining_sum (G : Network V E) (w : V → ℝ) (D S : Finset V) :
    ∑ v ∈ S, G.remaining w D v =
      (∑ v ∈ S \ D, w v) + ∑ v ∈ S \ D, G.incident D v := by
  rw [← sum_add_distrib,show S \ D = S.filter (fun v => v ∉ D) by ext; simp, sum_filter]
  exact sum_congr rfl fun v _ => by by_cases h : v ∈ D <;> simp [remaining,h]

theorem remaining_le (G : Network V E) (w : V → ℝ) (D S : Finset V) :
    (∑ v ∈ S, G.remaining w D v) ≤ G.outstanding w D S + G.cut S := by
  rw [remaining_sum,outstanding,add_assoc]
  apply add_le_add_right
  rw [incident,degree_sum,cut,cut,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have := G.nonneg e
  by_cases a : G.src e ∈ D <;> by_cases b : G.dst e ∈ D <;>
    by_cases s : G.src e ∈ S <;> by_cases t : G.dst e ∈ S <;>
    simp [cross,label_eq,a,b,s,t,this]

end Network
end GraphAlgorithms.Congestion

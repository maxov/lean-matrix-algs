import Algorithms.Graph.Congestion.Theory.Augmented

/-! The recursive boundary invariant (⋄) and the capacity condition (⋆)
from LRW §5. The bound below keeps both source and sink capacities. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

def inside (A : Finset V) (v : V) := if v ∈ A then G.incident A v else 0

def BoundaryFlow (P : V → V) (A : Finset V) (κ : ℝ) : Prop :=
  ∃ r : V → ℝ, (∀ v, 0 ≤ r v ∧ r v ≤ G.degree P v) ∧ G.Routes (G.inside A - r) κ

theorem initial_boundary [Fintype V] (P : V → V) {κ : ℝ} (h : 0 ≤ κ) : G.BoundaryFlow P univ κ := by
  refine ⟨0,fun v => ⟨le_rfl,G.degree_nonneg _ v⟩,0,?_,?_⟩
  · ext v
    simp [net,inside,incident,degree,label_eq]
  intro e
  simpa using mul_nonneg h (G.nonneg e)

/-- Initial source s₀ in Appendix B. This is the degree into R for
vertices in A outside R, and zero elsewhere. -/
def trimSupply (A R : Finset V) (v : V) :=
  if v ∈ A \ R then (G.induced A).incident R v else 0

def trimSource (P : V → V) (A R : Finset V) (ε φ : ℝ) (v : V) :=
  G.trimSupply A R v + ε * φ * G.rootWeight P A v

def trimSink (P : V → V) (A R : Finset V) (φ : ℝ) (v : V) :=
  if v ∈ R then 0 else 12 * φ * G.rootWeight P A v

theorem cut_inter_le (A S : Finset V) :
    G.cut (S ∩ A) ≤ G.cut S + ∑ v ∈ S ∩ A, G.incident A v := by
  rw [incident,degree_sum,cut,cut,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have := G.nonneg e
  by_cases a : G.src e ∈ A <;> by_cases b : G.dst e ∈ A <;>
    by_cases s : G.src e ∈ S <;> by_cases t : G.dst e ∈ S <;>
    simp [cross,label_eq,a,b,s,t,this]

variable [Fintype V] {G} {ps : List (V → V)} {A : Finset V} {κ γ : ℝ}

theorem BoundaryFlow.on_block (h : G.BoundaryFlow (last id ps) A κ)
    {R} (hr : R ∈ levels id ps) (x : V) :
    (∑ v ∈ block R x ∩ A, G.incident A v) ≤ (κ+1) * G.cut (block R x) := by
  obtain ⟨r,hr',f,eq,hf⟩ := h
  have b := (le_abs_self _).trans (hf.cut_le (block R x))
  rw [eq] at b
  simp only [Pi.sub_apply,inside,sum_sub_distrib,sum_ite_mem] at b
  have c : (∑ v ∈ block R x, r v) ≤ G.cut (block R x) := by
    rw [← G.block_degree]
    exact sum_le_sum fun v _ => (hr' v).2.trans (G.degree_mono (finer_last hr) v)
  linarith

theorem BoundaryFlow.local_bounds (h : G.BoundaryFlow (last id ps) A κ)
    {R} (hr : R ∈ levels id ps) (x : V) :
    let S := block R x ∩ A
    G.cut S ≤ (κ+2) * G.cut (block R x) ∧
    (∑ v ∈ S, G.rootWeight (last id ps) A v) ≤ (κ+2) * G.cut (block R x) := by
  have ub := h.on_block hr x
  refine ⟨by linarith [G.cut_inter_le A (block R x)], ?_⟩
  have c : (∑ v ∈ block R x ∩ A, G.degree (last id ps) v) ≤ G.cut (block R x) := by
    rw [← G.block_degree]
    exact (sum_le_sum fun v _ => G.degree_mono (finer_last hr) v).trans
      (sum_le_sum_of_subset_of_nonneg inter_subset_left (fun v _ _ => G.degree_nonneg _ v))
  have d : (∑ v ∈ block R x ∩ A, G.rootWeight (last id ps) A v) ≤
      ∑ v ∈ block R x ∩ A, (G.degree (last id ps) v + G.incident A v) :=
    sum_le_sum fun v _ => G.degree_refine _ _ v
  rw [sum_add_distrib] at d
  linarith

/-- The full compatibility condition for sources and sinks dominated by
the vertex weighting. The multiplier on the cut is γ. -/
theorem BoundaryFlow.compatible (h : G.BoundaryFlow (last id ps) A κ)
    {s t : V → ℝ} {a : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ γ)
    (bd : ∀ v ∈ A, s v + t v ≤ a * G.rootWeight (last id ps) A v) :
    G.Compatible A γ s t (levels id ps) ((a+γ)*(κ+2)) := by
  intro R hr x
  dsimp only
  obtain ⟨c,w⟩ := h.local_bounds hr x
  have b := sum_le_sum (s := block R x ∩ A) fun v hv => bd v (mem_inter.mp hv).2
  rw [sum_add_distrib,← mul_sum] at b
  linarith [mul_le_mul_of_nonneg_left w ha,mul_le_mul_of_nonneg_left c hg]

end GraphAlgorithms.Congestion.Network

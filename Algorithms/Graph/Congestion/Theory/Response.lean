import Algorithms.Graph.Congestion.Theory.Routine
import Algorithms.Graph.Congestion.Theory.Expected
import Algorithms.Graph.Congestion.Theory.Transport

/-! Legal responses to a single projection in the cut-matching game. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {P : V → V} {A W L U : Finset V} {a φ ε : ℝ} {K M : V → V → ℝ}
  {d p : V → ℝ}

theorem masked_total (U : Finset V) (d : V → ℝ) :
    (∑ u, masked U d u) = ∑ u ∈ U, d u := by simp [masked]

omit [Fintype V] in
theorem masked_mono (nd : ∀ v, 0 ≤ d v) (sub : U ⊆ W) (v : V) :
    masked U d v ≤ masked W d v := by
  by_cases h : v ∈ U
  · simp [masked,h,sub h]
  simp only [masked,h,ite_false]
  split; exacts [nd v,le_rfl]

theorem Matching.pays (h : G.Matching M (leftMass U L d) (masked (U \ L) d) a)
    (sub : U ⊆ W) (dom : ∀ u v, M u v ≤ K u v) {z : ℝ}
    (split : ProjectionSplit (masked W d) p z L) (u) (hu : u ∈ L) :
    masked U d u * (p u-z)^2 ≤ 24 * ∑ v, K u v * (p u-p v)^2 := by
  have eq : masked U d u = 24 * ∑ v, M u v := by
    rw [h.row]
    simp [leftMass,masked,hu]
    ring
  rw [eq,mul_assoc,sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro v _
  apply le_trans _ (mul_le_mul_of_nonneg_right (dom u v) (sq_nonneg _))
  by_cases hv : v ∈ L ∨ masked W d v = 0
  · have c := h.col v
    have z : masked (U \ L) d v = 0 := by
      unfold masked
      split
      next m =>
        obtain ⟨a,b⟩ := mem_sdiff.mp m
        simpa [masked,sub a] using hv.resolve_left b
      rfl
    rw [z] at c
    have zero := le_antisymm ((single_le_sum (fun x _ => h.pos x v)
      (mem_univ u)).trans c) (h.pos u v)
    simp [zero]
  exact mul_le_mul_of_nonneg_left (split.separated u hu v (not_or.mp hv).1 (not_or.mp hv).2) (h.pos u v)

structure Response (G : Network V E) (P : V → V) (A W U : Finset V)
    (φ ε : ℝ) (p : V → ℝ) (K : V → V → ℝ) : Prop where
  subset : U ⊆ W
  cost : (G.induced A).cut (A \ U) ≤ (G.induced A).cut (A \ W) +
    φ * ((∑ v ∈ W, G.rootWeight P A v) - (∑ v ∈ U, G.rootWeight P A v) + 3*ε*G.weight P A)
  size : (∑ v ∈ W, G.rootWeight P A v) - (∑ v ∈ U, G.rootWeight P A v) ≤ 7/12 * G.weight P A
  joint : Coupling (masked U (G.rootWeight P A)) K
  costK : ∀ S, (∑ u, ∑ v, K u v * |bit S u - bit S v|) ≤ 2*(1/(12*φ))*(G.induced A).cut S
  sparse : (entries K).card ≤ 3*A.card + 2*(live (G.induced A).cap).card
  stream : ∃ xs : List (Shipment V), xs.length ≤ A.card + (live (G.induced A).cap).card ∧
    K = completeMatching (masked U (G.rootWeight P A)) (shipments xs)
  progress : ∃ a L, ProjectionSplit (masked W (G.rootWeight P A)) p a L ∧
    ∀ u ∈ L, masked U (G.rootWeight P A) u * (p u-a)^2 ≤ 24 * ∑ v, K u v * (p u-p v)^2

theorem Fair.response {S : Finset (V ⊕ Option Bool)} {j : E ⊕ Option Bool × V → ℝ}
    {nn : ∀ i v, v ∈ A → 0 ≤ G.gameSpokes P A W L ε φ i v}
    (h : (G.attach A (G.gameSpokes P A W L ε φ) nn).Fair
      (.inr source) (.inr sink) (1+ε) S j)
    (he : 0 ≤ ε) (small : ε ≤ 1/18) (hp : 0 < φ) (sub : W ⊆ A)
    (split : ProjectionSplit (masked W (G.rootWeight P A)) p a L) :
    G.Response P A W (W \ leaves S) φ ε p
      (completeMatching (masked (W \ leaves S) (G.rootWeight P A))
        (G.gameExtraction P A W L φ S j).1) := by
  have nd (v) : 0 ≤ G.rootWeight P A v := G.degree_nonneg _ _
  have half : 2 * (∑ v ∈ W ∩ L, G.rootWeight P A v) ≤ G.weight P A := by
    have m := split.half
    rw [masked_total] at m
    simpa [masked,weight,inter_comm] using m.trans (sum_le_sum_of_subset_of_nonneg sub
      (fun v _ _ => nd v))
  obtain ⟨c,s⟩ := h.game_cut he small hp sub half
  obtain ⟨m,num,_,_,_,stream⟩ := h.game_matching he (by linarith) hp sub
  obtain ⟨k,dom,cost,len⟩ := m.coupling nd
  have := card_le_card (show W \ leaves S ⊆ A from sdiff_subset.trans sub)
  exact ⟨sdiff_subset,c,s,k,cost,by omega,⟨_,stream,rfl⟩,a,L,split,m.pays sdiff_subset dom split⟩

omit [Fintype E] in
theorem unmask_split (s : ProjectionSplit (masked W d) (masked W p) a L) (sub : L ⊆ W) :
    ProjectionSplit (masked W d) p a L := by
  refine ⟨s.half,?_,?_⟩
  · intro u h v no nz
    have hv : v ∈ W := by by_contra hv; simp [masked,hv] at nz
    simpa [masked,sub h,hv] using s.separated u h v no nz
  have eq (v) : masked W d v * (masked W p v-a)^2 = masked W d v * (p v-a)^2 := by
    by_cases m : v ∈ W <;> simp [masked,m]
  simpa only [eq] using s.spread

/-- Only the selected set is communicated to the fair routine. -/
def respondTo [FairRoutine V E] (G : Network V E) (P : V → V) (ps : List (V → V))
    (he : 0 ≤ ε) (small : ε ≤ 1/18) (hp : 0 < φ) (A W L : Finset V) :
    (Finset V × (V → V → ℝ)) × ℕ :=
  let fair := FairRoutine.solve G ps A (G.gameSpokes P A W L ε φ)
    (G.game_nonneg P A W L he hp.le) (1+ε) (by linarith) (by linarith)
  let U := W \ leaves fair.val.1
  let z := G.gameExtraction P A W L φ fair.val.1 fair.val.2
  ((U,completeMatching (masked U (G.rootWeight P A)) z.1),z.2)

/-- Reference answer. Select a weighted split, take one fair cut and
then fix a sparse matching update for that cut. -/
def answer [FairRoutine V E] (ps : List (V → V)) (he : 0 ≤ ε) (small : ε ≤ 1/18) (hp : 0 < φ) (sub : W ⊆ A)
    (pos : 0 < ∑ v ∈ W, G.rootWeight P A v) (p : V → ℝ) :
    {z : (Finset V × (V → V → ℝ)) × ℕ // G.Response P A W z.1.1 φ ε p z.1.2 ∧
      z.2 ≤ A.card + 3*(live (G.induced A).cap).card} := by
  have nd (v) : 0 ≤ masked W (G.rootWeight P A) v := by
    unfold masked
    split; exacts [G.degree_nonneg _ _,le_rfl]
  let d := masked W (G.rootWeight P A)
  have median := splitMeter_spec W nd (fun v h => by simp [masked,h])
    (by simpa [masked] using pos) (masked W p)
  let L := (splitMeter W d (masked W p)).1.2
  let fair := FairRoutine.solve G ps A (G.gameSpokes P A W L ε φ)
    (G.game_nonneg P A W L he hp.le) (1+ε) (by linarith) (by linarith)
  exact ⟨G.respondTo P ps he small hp A W L,
    fair.property.response he small hp sub (unmask_split median.1 median.2.1),
    (fair.property.game_matching he (by linarith) hp sub).2.2.2.1⟩

end GraphAlgorithms.Congestion.Network

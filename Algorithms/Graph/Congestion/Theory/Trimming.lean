import Algorithms.Graph.Congestion.Theory.TrimFair
import Algorithms.Graph.Congestion.Theory.Absorb

/-! Trimming, LRW Theorem 5.12. The reduced instance is built after
pruning. No path decomposition is needed for the two routing conclusions. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

omit [Fintype E] in
theorem Bounded.inactive {G : Network V E} {W : Finset V} {f : E → ℝ} {k : ℝ}
    (h : (G.induced W).Bounded f k) {v : V} (hv : v ∉ W) (e : E) :
    (G.induced W).column e v * f e = 0 := by
  by_cases both : G.src e ∈ W ∧ G.dst e ∈ W
  · have s : G.src e ≠ v := by grind
    have t : G.dst e ≠ v := by grind
    simp [column,Network.induced,s,t]
  have z : f e = 0 := abs_nonpos_iff.mp (by simpa [Network.induced,both] using h e)
  simp [z]

def masked (W : Finset V) (d : V → ℝ) (v : V) := if v ∈ W then d v else 0

variable [Fintype V] {G} {P : V → V} {A R B : Finset V} {φ ε γ : ℝ}

/-- The delivery and mixing requirements depend only on the surviving
region W and the original A. -/
def Delivers (G : Network V E) (P : V → V) (A B : Finset V) (φ : ℝ) : Prop :=
  let W := A \ B
  (G.induced W).Absorbs (masked W ((G.induced A).incident B))
    (masked W (fun v => 24*φ * G.rootWeight P A v)) 2

/-- Gain on an induced region X lets the surviving vertices send the
boundary supply via X. In particular X may contain transit vertices
that are neither sources nor sinks. -/
theorem delivery_on {X : Finset V} (sub : A \ B ⊆ X) (hp : 0 ≤ φ)
    (gain : ∃ f, (G.induced X).Bounded f 1 ∧ ∀ v ∈ X,
      masked (A \ B) ((G.induced A).incident B) v ≤
        2 * (G.induced X).net f v + masked (A \ B) (fun v => 24*φ * G.rootWeight P A v) v) :
    (G.induced X).Absorbs (masked (A \ B) ((G.induced A).incident B))
      (masked (A \ B) (fun v => 24*φ * G.rootWeight P A v)) 2 := by
  obtain ⟨f,hf,h⟩ := gain
  let W := A \ B
  let H := G.induced X
  let b := masked W ((G.induced A).incident B)
  let w := masked W (fun v => 24*φ * G.rootWeight P A v)
  have le (v : V) : b v ≤ 2 * H.net f v + w v := by
    by_cases hv : v ∈ X
    · exact h v hv
    have z : H.net f v = 0 := sum_eq_zero fun e _ => hf.inactive hv e
    have no : v ∉ W := fun m => hv (sub m)
    simp [z,b,w,masked,no]
  apply absorbs_of_cuts (b := b) (w := w) _ _ (by norm_num : (0:ℝ) ≤ 2)
  · intro S
    have s := sum_le_sum (s := S) fun v _ => le v
    rw [sum_add_distrib,← mul_sum] at s
    have ub : (∑ v ∈ S, H.net f v) ≤ H.cut S := by
      simpa [H,W] using (le_abs_self _).trans (hf.cut_le S)
    exact s.trans (add_le_add_left (mul_le_mul_of_nonneg_left ub (by norm_num)) _)
  · intro v
    unfold b masked
    split
    · exact incident_nonneg _ _ _
    exact le_rfl
  intro v
  unfold w masked
  split
  · exact mul_nonneg (by positivity) (G.degree_nonneg _ _)
  exact le_rfl

theorem delivery (hp : 0 ≤ φ)
    (gain : ∃ f, (G.induced (A \ B)).Bounded f 1 ∧ ∀ v ∈ A \ B,
      (G.induced A).incident B v ≤
        2 * (G.induced (A \ B)).net f v + 24*φ * G.rootWeight P A v) :
    G.Delivers P A B φ := by
  obtain ⟨f,hf,h⟩ := gain
  apply delivery_on (Subset.refl _) hp
  refine ⟨f,hf,fun v hv => ?_⟩
  simpa only [masked,ite_eq_left hv] using h v hv

theorem Absorbs.trim_mixing {X : Finset V} (subX : X ⊆ A)
    (h : (G.induced X).Absorbs (masked (A \ B) ((G.induced A).incident B))
      (masked (A \ B) (fun v => 24*φ * G.rootWeight P A v)) 2)
    (hp : 0 ≤ φ) (sub : R ⊆ B)
    {c : ℝ} (mix : (G.induced A).Mixing (masked (A \ R) (G.rootWeight P A)) c) :
    (G.induced A).Mixing
      (masked (A \ B) (G.rootWeight P A) + masked (A \ B) ((G.induced A).incident B))
      (2+(1+24*φ)*c) := by
  rw [← G.induced_inter subX] at h
  apply (h.lift (by norm_num)).mix (by norm_num) _ (by positivity : 0 < 1+24*φ) _ mix
  · intro v
    have hn : 0 ≤ G.rootWeight P A v := G.degree_nonneg _ v
    unfold masked
    split <;> positivity
  intro v
  have hn : 0 ≤ G.rootWeight P A v := G.degree_nonneg _ v
  by_cases hv : v ∈ A \ B
  · have hv' : v ∈ A \ R := sdiff_subset_sdiff (Subset.refl _) sub hv
    simp only [masked,ite_eq_left hv,ite_eq_left hv']
    exact le_of_eq (by ring)
  simp only [masked,ite_eq_right hv,zero_add]
  split <;> positivity

theorem Delivers.mixing (h : G.Delivers P A B φ) (hp : 0 ≤ φ) (sub : R ⊆ B)
    {c : ℝ} (mix : (G.induced A).Mixing (masked (A \ R) (G.rootWeight P A)) c) :
    (G.induced A).Mixing
      (masked (A \ B) (G.rootWeight P A) + masked (A \ B) ((G.induced A).incident B))
      (2+(1+24*φ)*c) := by
  exact Absorbs.trim_mixing sdiff_subset h hp sub mix

structure Trimmed (G : Network V E) (P : V → V) (A R B : Finset V) (φ ε : ℝ) : Prop where
  contains : R ⊆ B
  subset : B ⊆ A
  bounds : G.TrimBounds P A R B φ ε
  sends : G.Delivers P A B φ

/-- A single fair pair after pruning suffices. Only the preprocessed
region is passed to the oracle. -/
theorem trimming {ps : List (V → V)} {κ : ℝ} (flow : G.BoundaryFlow (last id ps) A κ)
    (sub : R ⊆ A) (he : 0 ≤ ε) (hp : 0 ≤ φ) (hg : 0 ≤ γ)
    (small : γ ≤ 1/6) (err : 2*γ ≤ ε*φ) :
    let U := G.removed A R φ κ (levels id ps)
    let T := R ∪ U
    let P := last id ps
    let H := G.attach (A \ T) (G.trimSpokes P A T ε φ γ) (G.trim_nonneg P A T he hp hg)
    ∀ S j, H.Fair (.inr source) (.inr sink) (3/2) S j →
      G.Trimmed P A R (expanded A T S) φ ε := by
  intro U T P H S j h
  have tu : U ⊆ A := inter_subset_right
  have st : T ⊆ A := union_subset sub tu
  have cut := h.trim_bounds he hp
  have gain := h.trim_gain hg small err
  have b := (flow.lift_trim hp R _ cut).1
  have ub : U ⊆ expanded A T S :=
    (show U ⊆ T from subset_union_right).trans subset_union_left
  rw [union_eq_right.mpr ub] at b
  refine ⟨?_,?_,b,delivery hp gain⟩
  · exact (show R ⊆ T from subset_union_left).trans subset_union_left
  exact union_subset st (inter_subset_right.trans sdiff_subset)

/-- Reference existence of a trimmed set. The reduction above also works
for approximate fair pairs, so this choice need not be used by clients. -/
theorem exists_trimmed {ps : List (V → V)} {κ : ℝ}
    (flow : G.BoundaryFlow (last id ps) A κ) (sub : R ⊆ A)
    (he : 0 < ε) (hp : 0 < φ) :
    ∃ B, G.Trimmed (last id ps) A R B φ ε := by
  let γ := min (1/6) (ε*φ/2)
  have hg : 0 < γ := by unfold γ; positivity
  have err : 2*γ ≤ ε*φ := by have : γ ≤ ε*φ/2 := min_le_right _ _; linarith
  let T := R ∪ G.removed A R φ κ (levels id ps)
  let P := last id ps
  let H := G.attach (A \ T) (G.trimSpokes P A T ε φ γ) (G.trim_nonneg P A T he.le hp.le hg.le)
  obtain ⟨S,j,h⟩ := H.exists_fair (s := .inr source) (t := .inr sink)
    (by simp [source,sink]) (by norm_num : (1:ℝ) ≤ 3/2)
  exact ⟨_,trimming flow sub he.le hp.le hg.le (min_le_left _ _) err S j h⟩

end GraphAlgorithms.Congestion.Network

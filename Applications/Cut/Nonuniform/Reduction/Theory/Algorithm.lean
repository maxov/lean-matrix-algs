import Applications.Cut.Nonuniform.Reduction.Theory.Transport
import Applications.Cut.Nonuniform.Reduction.Theory.Weight
import Applications.Cut.Nonuniform.Reduction.Theory.Mesh
import Applications.Cut.Nonuniform.Embedding.Theory.Scales
import Applications.Cut.Nonuniform.Reduction.Theory.Fast

/-!
# Executable rounding from rational vectors

No real oracle, stored tables or preselected parameters occur in the
computation. A seed consists of one sign per input dimension and one per
selected rational scale. All proofs use the exact uniform finite distribution.
-/
namespace SC
open Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I]

def distances (v : V → I → ℚ) (x y : V) : ℚ := ∑ i, (v x i - v y i)^2

abbrev Seed (v : V → I → ℚ) :=
  (I → Bool) × (↥(rationalScales (distances v)) → Bool)

def fastSampler (v : V → I → ℚ) (w : Seed v) (x : V) : ℚ :=
  let d := distances v
  let raw z := rationalProj (v z) w.1
  rationalProj (fun r : ↥(rationalScales d) =>
    scaleWeight r.val * fastScore d r.val (mesh d r.val) raw x) w.2

def roundCut (v : V → I → ℚ) (C D : V → V → ℚ) (w : Seed v) : Finset V :=
  rationalSweep C D (fastSampler v w)

noncomputable def coord (v : V → I → ℚ) (x : V) (i : I) := (v x i : ℝ)
omit [Fintype V] [DecidableEq V] in
theorem coord_eq (v : V → I → ℚ) (x y : V) :
    energy (coord v x - coord v y) = realWeights (distances v) x y := by
  simp only [energy, Pi.sub_apply, coord, distances, realWeights, Rat.cast_sum, Rat.cast_pow,
    Rat.cast_sub]

variable [DecidableEq I]

private theorem exact_grid (v : V → I → ℚ) (hd : Valid (realWeights (distances v))) (q : ℚ) :
    ∃ g : Grid V, 0 < q →
      AtScale (realWeights (distances v)) (coord v) (q : ℝ)
        (score (realWeights (distances v)) (coord v) (q : ℝ) g) ∧
      ∀ x ε, (fastScore (distances v) q (mesh (distances v) q)
        (fun z => rationalProj (v z) ε) x : ℝ) =
        score (realWeights (distances v)) (coord v) (q : ℝ) g x ε := by
  by_cases h : 0 < q
  · obtain ⟨g, hm, hg, hs⟩ := mesh_spec (distances v) (coord v) hd (coord_eq v) q h
    refine ⟨g, fun _ => ⟨hs, ?_⟩⟩
    intro x ε
    rw [fastScore_cast _ hd q h _ g hm hg]
    simp only [rationalProj_cast]
    rfl
  · obtain ⟨g, -⟩ := mesh_spec (distances v) (coord v) hd (coord_eq v) 1 (by norm_num)
    exact ⟨g, fun he => (h he).elim⟩

/-- Finite success guarantee for the executable rational code. The only
metric hypothesis beyond the vector representation is the triangle inequality,
which we package with its three automatic consequences here. -/
theorem algorithm_success (v : V → I → ℚ)
    (hd : Valid (realWeights (distances v))) (hn : 2 ≤ Fintype.card V)
    (C D : V → V → ℚ) (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (hp : 0 < cost (realWeights D) (realWeights (distances v))) :
    1/67108864 ≤ prob (fun w => wins (realWeights C) (realWeights D)
      (realWeights (distances v)) (roundCut v C D w)) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let d := distances v
  let S := rationalScales d
  obtain ⟨hpos, cover, fine, hlog, hsize⟩ := rationalScales_spec d hd
  have pos (q : ℚ) (hq : q ∈ S) : 0 < q :=
    Rat.cast_pos.mp (hpos (q : ℝ) (mem_image_of_mem _ hq))
  choose g hg using exact_grid v hd
  let G : ℝ → Grid V := Function.extend (fun q : ℚ => (q : ℝ)) g (fun _ => g 0)
  let W : ℝ → ℚ := Function.extend (fun q : ℚ => (q : ℝ)) scaleWeight (fun _ => 0)
  have eG (q : ℚ) : G (q : ℝ) = g q := Rat.cast_injective.extend_apply _ _ _
  have eW (q : ℚ) : W (q : ℝ) = scaleWeight q := Rat.cast_injective.extend_apply _ _ _
  let P : Plan V := ⟨castSet S, G, W, hsize⟩
  have pg : Good (realWeights d) (coord v) P := by
    refine ⟨hpos, ?_, cover, fine, hlog, ?_⟩
    · intro r hr
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
      dsimp only [P]
      rw [eW]
      exact scaleWeight_spec _ (pos _ hq)
    · intro r hr
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
      dsimp only [P]
      rw [eG]
      exact (hg q (pos q hq)).1
  have h := plan_success (v := coord v) (C := realWeights C) (D := realWeights D)
    hd (coord_eq v) pg hn (realWeights_nonneg hc) (realWeights_nonneg hw) hp
  refine h.trans (transport S _ _ ?_)
  intro ε σ hs
  apply rationalSweep_wins C D _ _ hp
  have eq : (fun x => (fastSampler v (ε, σ ∘ labelEquiv S) x : ℝ)) =
      sampler (realWeights d) (coord v) P (ε,σ) := by
    funext x
    unfold fastSampler sampler
    rw [rationalProj_cast]
    apply Fintype.sum_equiv (labelEquiv S)
    intro q
    change sg (σ (labelEquiv S q)) * ((scaleWeight q.val *
      fastScore d q.val (mesh d q.val) (fun z => rationalProj (v z) ε) x : ℚ) : ℝ) =
      sg (σ (labelEquiv S q)) * ((W (q.val : ℝ) : ℝ) *
        score (realWeights d) (coord v) (q.val : ℝ) (G (q.val : ℝ)) x ε)
    rw [Rat.cast_mul, eW, eG, (hg q.val (pos _ q.property)).2 x ε]
  rw [eq]
  exact hs

end SC

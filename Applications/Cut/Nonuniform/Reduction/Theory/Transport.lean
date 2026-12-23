import Applications.Cut.Nonuniform.Reduction.Theory.Exact
/-! Match the labels on rational and real radii before comparing random seeds. -/
noncomputable section
namespace SC
open Finset

def castSet (S : Finset ℚ) := S.image (fun q : ℚ => (q : ℝ))
def labelMap (S : Finset ℚ) (r : ↥S) : ↥(castSet S) :=
  ⟨(r.val : ℝ), mem_image_of_mem _ r.property⟩

def labelEquiv (S : Finset ℚ) : ↥S ≃ ↥(castSet S) :=
  Equiv.ofBijective (labelMap S) (by
    constructor
    · intro u v h
      exact Subtype.ext (Rat.cast_injective (congrArg Subtype.val h : (u.val : ℝ) = (v.val : ℝ)))
    · rintro ⟨r,hr⟩
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hr
      exact ⟨⟨q,hq⟩, rfl⟩)

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- Transfer an arbitrary statement about probabilities on real labels to
the same event on rational labels. -/
theorem transport (S : Finset ℚ)
    (q : ((I → Bool) × (↥S → Bool)) → Prop)
    (p : Coins I (castSet S) → Prop)
    (h : ∀ ε σ, p (ε, σ) → q (ε, σ ∘ labelEquiv S)) :
    prob p ≤ prob q := by
  let e : Coins I (castSet S) ≃ ((I → Bool) × (↥S → Bool)) :=
    (Equiv.refl _).prodCongr ((labelEquiv S).symm.arrowCongr (Equiv.refl Bool))
  rw [← prob_comp_equiv e q]
  exact prob_mono fun w => h w.1 w.2

end SC

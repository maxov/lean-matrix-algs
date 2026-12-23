import Algorithms.Solvers.ConjugateGradient.Theory.Iteration
import Algorithms.Solvers.Chebyshev.Theory.Spectrum
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# Conjugate gradient orthogonality

The invariant uses only the current state and a subspace of directions.
Multiplication by BA sends that subspace into its extension by the new
direction. This is enough to control all earlier directions without storing
them in the algorithm.
-/
noncomputable section
namespace MatrixAlgorithms.ConjugateGradient
open Chebyshev

variable {n : ℕ} (A B : Vec n →ₗ[ℝ] Vec n) (s : State ℝ (Vec n))
  (S : Submodule ℝ (Vec n))

def gain := dotProduct s.r (B s.r)
def direction := B s.r + (gain B s / s.prev) • s.p
def rate := gain B s / energy A (direction B s)

def extend (p : Vec n) := S ⊔ Submodule.span ℝ {p}

theorem included (p : Vec n) : S ≤ extend S p := le_sup_left

theorem added (p : Vec n) : p ∈ extend S p :=
  Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton p))

theorem split {p v : Vec n} (hv : v ∈ extend S p) :
    ∃ u ∈ S, ∃ c : ℝ, v = u + c • p := by
  obtain ⟨u, hu, w, hw, eq⟩ := Submodule.mem_sup.mp hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨u, hu, c, eq.symm⟩

/-- Exact conjugate gradient needs no spectral interval. The preconditioner
only needs a symmetric pairing on im A that detects nonzero residuals. -/
structure Admissible : Prop where
  symm : ∀ x y, dotProduct (A x) y = dotProduct (A y) x
  nonneg : ∀ x, 0 ≤ energy A x
  precond : ∀ x y, dotProduct (A x) (B (A y)) = dotProduct (A y) (B (A x))
  detects : ∀ x, dotProduct (A x) (B (A x)) = 0 → A x = 0

theorem admissible_of_spectrum {A B : Vec n →ₗ[ℝ] Vec n} {m M : ℝ}
    (h : Spectrum A B m M) : Admissible A B := by
  refine ⟨h.symm, h.nonneg, h.precond, ?_⟩
  intro x eq
  have bound : m * energy A x ≤ 0 := (h.bounds x).1.trans_eq eq
  have null : energy A x = 0 :=
    (le_of_mul_le_mul_left (bound.trans_eq (mul_zero m).symm) h.positive).antisymm
      (h.nonneg _)
  apply dotProduct_self_eq_zero.mp
  rw [h.symm x]
  exact orthogonal_of_energy_zero h.symm h.nonneg null _

theorem identity_admissible (symm : ∀ x y, dotProduct (A x) y = dotProduct (A y) x)
    (nonneg : ∀ x, 0 ≤ energy A x) : Admissible A LinearMap.id :=
  ⟨symm, nonneg, fun _ _ => dotProduct_comm _ _, fun _ => dotProduct_self_eq_zero.mp⟩

structure Invariant (z : Vec n) : Prop where
  residual : A (z - s.x) = s.r
  orth : ∀ u ∈ S, dotProduct s.r u = 0
  conjugate : ∀ u ∈ S, dotProduct (A (direction B s)) u = 0
  correction : direction B s - B s.r ∈ S
  image : ∀ u ∈ S, B (A u) ∈ extend S (direction B s)

namespace Invariant
variable {A B s S} {z : Vec n}
  (h : Admissible A B) (i : Invariant A B s S z)

local notation "P₀" => direction B s
local notation "G₀" => gain B s
local notation "α" => rate A B s
local notation "S₁" => extend S P₀
local notation "s₁" => step dotProduct A B s
local notation "P₁" => direction B s₁
local notation "G₁" => gain B s₁

include i

theorem projected : dotProduct s.r P₀ = G₀ := by
  have v := i.orth _ i.correction
  rw [dotProduct_sub, sub_eq_zero] at v
  exact v

theorem residual_next : A (z - (s₁).x) = (s₁).r := by
  change A (z - (s.x + α • P₀)) = s.r - α • A P₀
  rw [← sub_sub, map_sub, i.residual, map_smul]

theorem residual_image : B s.r ∈ S₁ := by
  have hc := included S P₀ i.correction
  simpa using (S₁).sub_mem (added S P₀) hc

include h

theorem gain_zero : G₀ = 0 ↔ s.r = 0 := by
  constructor
  · intro hg
    rw [← i.residual]
    apply h.detects
    rw [i.residual]
    exact hg
  · intro hr
    simp [gain, hr]

theorem no_breakdown (hr : s.r ≠ 0) : energy A P₀ ≠ 0 := by
  intro e
  apply hr
  rw [← i.gain_zero h, ← i.projected, ← i.residual]
  exact orthogonal_of_energy_zero h.symm h.nonneg e _

theorem orth_next (u : Vec n) (hu : u ∈ S₁) : dotProduct (s₁).r u = 0 := by
  have cancel : α * energy A P₀ = G₀ := by
    by_cases hr : s.r = 0
    · simp [rate, (i.gain_zero h).mpr hr]
    exact div_mul_cancel₀ _ (i.no_breakdown h hr)
  obtain ⟨v,hv,c,rfl⟩ := split S hu
  change dotProduct (s.r - α • A P₀) (v + c • P₀) = 0
  simp only [sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul,
    smul_eq_mul, i.orth v hv, i.conjugate v hv, i.projected]
  unfold energy at cancel
  rw [← cancel]
  ring

private theorem orth_preconditioned : dotProduct s.r (B (s₁).r) = 0 := by
  rw [← i.residual, ← i.residual_next, h.precond, i.residual, i.residual_next]
  exact i.orth_next h _ i.residual_image

private theorem new_conjugate : dotProduct (A P₀) P₁ = 0 := by
  by_cases hr : s.r = 0
  · simp [direction, gain, hr]
  have hg : G₀ ≠ 0 := (i.gain_zero h).not.mpr hr
  have hp := i.no_breakdown h hr
  have eq : G₁ = -(α * dotProduct (A P₀) (B (s₁).r)) := by
    change dotProduct (s.r - α • A P₀) (B (s₁).r) = _
    rw [sub_dotProduct, i.orth_preconditioned h, zero_sub, smul_dotProduct, smul_eq_mul]
  change dotProduct (A P₀) (B (s₁).r + (G₁ / G₀) • P₀) = 0
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul, eq]
  change _ + (-(G₀ / energy A P₀ * _) / G₀) * energy A P₀ = 0
  field_simp
  ring

theorem conjugate_next (u : Vec n) (hu : u ∈ S₁) : dotProduct (A P₁) u = 0 := by
  obtain ⟨v,hv,c,rfl⟩ := split S hu
  rw [dotProduct_add, dotProduct_smul, h.symm P₁ P₀, i.new_conjugate h, smul_zero, add_zero]
  change dotProduct (A (B (s₁).r + (G₁ / G₀) • P₀)) v = 0
  rw [map_add, map_smul, add_dotProduct, smul_dotProduct, i.conjugate _ hv, smul_zero,
    add_zero, h.symm, ← i.residual_next, h.precond, i.residual_next]
  exact i.orth_next h _ (i.image v hv)

private theorem image_direction : B (A P₀) ∈ extend S₁ P₁ := by
  by_cases hr : s.r = 0
  · simp [direction, gain, hr]
  have ha : α ≠ 0 := div_ne_zero ((i.gain_zero h).not.mpr hr) (i.no_breakdown h hr)
  have h0 := included S₁ P₁ i.residual_image
  have h1 : B (s₁).r ∈ extend S₁ P₁ := by
    have hp : B (s₁).r + (G₁ / G₀) • P₀ ∈ extend S₁ P₁ := added S₁ P₁
    simpa using (extend S₁ P₁).sub_mem hp
      (included S₁ P₁ ((S₁).smul_mem (G₁ / G₀) (added S P₀)))
  have diff := (extend S₁ P₁).sub_mem h0 h1
  change B s.r - B (s.r - α • A P₀) ∈ _ at diff
  rw [map_sub, map_smul, sub_sub_cancel, Submodule.smul_mem_iff _ ha] at diff
  exact diff

theorem next : Invariant A B s₁ S₁ z := by
  refine ⟨i.residual_next, i.orth_next h, i.conjugate_next h, ?_, ?_⟩
  · change B (s₁).r + (G₁ / G₀) • P₀ - B (s₁).r ∈ S₁
    rw [add_sub_cancel_left]
    exact (S₁).smul_mem _ (added S P₀)
  intro u hu
  obtain ⟨v,hv,c,rfl⟩ := split S hu
  rw [map_add, map_smul, map_add, map_smul]
  exact (extend S₁ P₁).add_mem (included S₁ P₁ (i.image _ hv))
    ((extend S₁ P₁).smul_mem c (i.image_direction h))

end Invariant
end MatrixAlgorithms.ConjugateGradient

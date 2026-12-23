import Applications.Cut.Nonuniform.Reduction.Theory.FromGram

/-! Exact demand normalization and a solver specification. -/
namespace SC
open Finset
variable {V : Type} [Fintype V]

/-- A rational feasible point of the demand-normalized SDP. -/
structure Ready (D Q : V → V → ℚ) : Prop where
  symm : ∀ x y, Q x y = Q y x
  psd : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y
  tri : ∀ x y z, gramDist Q x z ≤ gramDist Q x y + gramDist Q y z
  norm : cost (realWeights D) (gramDist Q) = 1

def gramCost (W Q : V → V → ℚ) : ℚ :=
  ∑ x, ∑ y, W x y * (Q x x + Q y y - 2 * Q x y)

def normalizeGram (D Q : V → V → ℚ) (x y : V) := Q x y / gramCost D Q

theorem gramCost_cast (W Q : V → V → ℚ) :
    (gramCost W Q : ℝ) = cost (realWeights W) (gramDist Q) := by
  simp only [gramCost, gramDist, cost, Rat.cast_sum, Rat.cast_mul, realWeights]

theorem normalizeGram_dist (D Q : V → V → ℚ) :
    gramDist (normalizeGram D Q) = fun x y => gramDist Q x y / cost (realWeights D) (gramDist Q) := by
  funext x y
  rw [← gramCost_cast]
  simp only [gramDist, normalizeGram, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_mul]
  ring

theorem normalizeGram_ready (D Q : V → V → ℚ)
    (hs : ∀ x y, Q x y = Q y x)
    (hq : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y)
    (ht : ∀ x y z, gramDist Q x z ≤ gramDist Q x y + gramDist Q y z)
    (hp : 0 < cost (realWeights D) (gramDist Q)) : Ready D (normalizeGram D Q) := by
  refine ⟨fun x y => by simp only [normalizeGram, hs x y], ?_, ?_, ?_⟩
  · intro f
    have hd := Rat.cast_pos.mp ((gramCost_cast D Q).symm ▸ hp : (0 : ℝ) < gramCost D Q)
    simpa only [sum_div, ← mul_div_assoc, div_mul_eq_mul_div, normalizeGram] using
      div_nonneg (hq f) hd.le
  · rw [normalizeGram_dist]
    intro x y z
    rw [← add_div]
    exact div_le_div_of_nonneg_right (ht x y z) hp.le
  · rw [normalizeGram_dist, cost_div, div_self hp.ne']

theorem Ready.feasible {D Q : V → V → ℚ} (h : Ready D Q) :
    Feasible (realWeights D) (gramDist Q) := by
  obtain ⟨n, v, hv⟩ := rational_distances Q h.symm h.psd
  exact ⟨Valid.of_energy (coord v) hv h.tri, h.norm, n, coord v, hv⟩

end SC

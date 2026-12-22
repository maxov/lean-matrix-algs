import Algorithms.Graph.Congestion.Theory.Distortion

/-! Expected contraction for an adaptive matching game. The next
state can use any legal response to the observed projection. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset SC
variable {V : Type} [Fintype V] [DecidableEq V] {w r : V → ℝ}
  {K X : V → V → ℝ} {b : ℕ}

def contracts (w : V → ℝ) (X : V → V → ℝ) (b : ℕ) (ε : V → Bool) (loss : ℝ) : Prop :=
  0 ≤ loss ∧ (distortion X ε < 2^b →
    projected w w (projection X ε) ≤ 3072*b*loss)

omit [DecidableEq V] in
theorem Coupling.contracts (h : Coupling r K) (le : ∀ u, r u ≤ w u)
    (half : (∑ u, w u) ≤ 2 * ∑ u, r u) (b : ℕ) (ε : V → Bool) {a : ℝ} {L : Finset V}
    (split : ProjectionSplit w (projection X ε) a L)
    (pay : ∀ u ∈ L, r u * (projection X ε u-a)^2 ≤
      24 * ∑ v, K u v*(projection X ε u-projection X ε v)^2) :
    let Y := diffuse r K X
    GraphAlgorithms.Congestion.contracts w X b ε
      (scatter w w X X - scatter r r Y Y) := by
  have hw (u) := (h.weight u).trans (le u)
  have diff (u) : 0 ≤ (w-r) u := sub_nonneg.mpr (le u)
  have rem := scatter_nn diff hw X X
  have mov := movement_nn h.pos X
  have vol : 0 ≤ ∑ u, r u := sum_nonneg fun u _ => h.weight u
  have drop := h.scatter_drop le X
  refine ⟨le_trans (by positivity) drop,fun good => ?_⟩
  apply (split.progress hw le h.pos pay).trans
  have bd := low_distortion X ε b good
  have q := projected_le diff hw bd
  have t := travel_le h.pos bd
  have wn : 0 ≤ ∑ u, w u := sum_nonneg fun u _ => hw u
  have bn : 0 ≤ (b:ℝ) := Nat.cast_nonneg _
  linarith only [q,mul_le_mul_of_nonneg_left t wn,
    mul_le_mul_of_nonneg_right half (mul_nonneg bn mov),
    mul_le_mul_of_nonneg_left drop bn,mul_nonneg bn rem]

omit [DecidableEq V] in
theorem contracts_done (hw : ∀ u, 0 ≤ w u) (X : V → V → ℝ) (b : ℕ) (ε : V → Bool) :
    contracts w X b ε (scatter w w X X - 0) := by
  have nn := scatter_nn hw hw X X
  refine ⟨by linarith,fun g => ?_⟩
  linarith [projected_le hw hw (low_distortion X ε b g),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) b) nn]

theorem expected_contraction (hw : ∀ u, 0 ≤ w u)
    (size : 4*(Fintype.card V : ℝ)^3 ≤ 2^b) (pos : 0 < b)
    (next : (V → Bool) → ℝ)
    (progress : ∀ ε, contracts w X b ε (scatter w w X X - next ε)) :
    av next ≤ (1-1/(6144*b)) * scatter w w X X := by
  let n := (Fintype.card V : ℝ)
  let z := scatter w w X X
  have zn : 0 ≤ z := scatter_nn hw hw X X
  have nn : 0 ≤ n := by unfold n; positivity
  have bp : 0 < (b:ℝ) := by positivity
  let fee := n*z / 2^b
  have fn : 0 ≤ fee := by unfold fee; positivity
  have each (ε) : projected w w (projection X ε) ≤
      3072*b*(z - next ε) + fee*distortion X ε := by
    by_cases good : distortion X ε < 2^b
    · exact ((progress ε).2 good).trans (le_add_of_nonneg_right
        (mul_nonneg fn (distortion_nn _ _)))
    have paid : n*z ≤ fee*distortion X ε := by
      have := mul_le_mul_of_nonneg_left (le_of_not_gt good) fn
      simpa [fee,div_mul_cancel₀] using this
    have bd : projected w w (projection X ε) ≤ n*z := projected_le hw hw
      (fun u v => by rw [projection,projection,proj_diff]; exact proj_bound _ _)
    exact (bd.trans paid).trans (le_add_of_nonneg_left
      (mul_nonneg (by positivity) (progress ε).1))
  have cost : fee * av (distortion X) ≤ z/2 := by
    apply (mul_le_mul_of_nonneg_left (distortion_av X) fn).trans
    change n*z/2^b*(2*n^2) ≤ z/2
    change 4*n^3 ≤ (2:ℝ)^b at size
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right size zn]
  have ub := av_mono each
  rw [projected_av,av_add,av_mul,av_sub,av_const,av_mul] at ub
  change z ≤ _ at ub
  change _ ≤ _ * z
  rw [sub_mul,one_mul,one_div,inv_mul_eq_div]
  apply le_sub_iff_add_le.mpr
  rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith

end GraphAlgorithms.Congestion

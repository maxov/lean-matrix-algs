import Applications.Cut.Nonuniform.Relaxation.Theory.Matrix
import Applications.Cut.Nonuniform.Reduction.Theory.Exact

/-!
Entrywise rational approximation with a diagonal correction. Rounding upward
controls the change of each squared distance. The correction protects both
positive semidefiniteness and the triangle constraints, including tight ones.
-/

noncomputable section
open Finset
namespace SC

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The quadratic-form error from entrywise perturbations of size δ is bounded
by δ times the number of vertices times the squared norm. -/
private theorem shift_psd {Q P : V → V → ℝ} {δ b : ℝ}
    (hp : ∀ f : V → ℝ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y)
    (hd : 0 ≤ δ) (hb : δ * Fintype.card V ≤ b)
    (ha : ∀ x y, |Q x y - P x y| ≤ δ) (f : V → ℝ) :
    0 ≤ ∑ x, ∑ y, f x * (P x y + if x = y then b else 0) * f y := by
  have hpair (x y : V) :
      f x * Q x y * f y ≤ f x * P x y * f y + δ * (|f x| * |f y|) := by
    rw [← sub_le_iff_le_add', ← sub_mul, ← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul, abs_mul, mul_left_comm δ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (ha x y) (abs_nonneg _)) (abs_nonneg _)
  have hcs : (∑ x, |f x|)^2 ≤ (Fintype.card V : ℝ) * ∑ x, (f x)^2 := by
    simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun _ : V => (1 : ℝ))
      (fun x => |f x|)
  have hsum : (∑ x, ∑ y, δ * (|f x| * |f y|)) = δ * (∑ x, |f x|)^2 := by
    rw [sq, sum_mul_sum]
    simp only [mul_sum]
  have hdiag : (∑ x, ∑ y, f x * (if x = y then b else 0) * f y) =
      b * ∑ x, (f x)^2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_eq, mem_univ, ite_true]
    ring
  calc
    0 ≤ ∑ x, ∑ y, f x * Q x y * f y := hp f
    _ ≤ ∑ x, ∑ y, (f x * P x y * f y + δ * (|f x| * |f y|)) :=
      sum_le_sum fun x _ => sum_le_sum fun y _ => hpair x y
    _ ≤ _ := by
      simp only [mul_add, add_mul, sum_add_distrib, hsum, hdiag]
      apply add_le_add_right
      refine (mul_le_mul_of_nonneg_left hcs hd).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _)

/-- Rational Gram matrices with exact triangle inequalities can approximate
the squared distances of a feasible real Gram matrix from above. -/
theorem rational_perturb {D Q : V → V → ℝ} (h : matrixFeasible D Q) {e : ℝ} (he : 0 < e) :
    ∃ R : V → V → ℚ, (∀ x y, R x y = R y x) ∧
      (∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * R x y * f y) ∧
      (∀ x y z, gramDist R x z ≤ gramDist R x y + gramDist R y z) ∧
      (∀ x y, gramMetric Q x y ≤ gramDist R x y ∧ gramDist R x y ≤ gramMetric Q x y + e) := by
  obtain ⟨hQ, _, ht⟩ := h
  obtain ⟨hs, hp⟩ := (posSemidef_iff Q).mp hQ
  obtain ⟨δ, hd, hd'⟩ := exists_rat_btwn
    (show 0 < e / (2 * (Fintype.card V : ℝ) + 8) by positivity)
  have hdmax := (lt_div_iff₀ (by positivity : 0 < 2 * (Fintype.card V : ℝ) + 8)).mp hd'
  let b := δ * ((Fintype.card V : ℚ) + 3)
  have hb : (b : ℝ) = (δ : ℝ) * ((Fintype.card V : ℝ) + 3) := by
    simp only [b, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat]
  have hbase : (δ : ℝ) * Fintype.card V ≤ (b : ℝ) := by linarith only [hd, hb]
  have hmin : 3 * (δ : ℝ) ≤ b := by
    linarith only [hb, mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]
  have hmax : 2 * (b : ℝ) + 2 * δ ≤ e := by linarith only [hb, hdmax]
  have hex (t : ℝ) : ∃ q : ℚ, t < (q : ℝ) ∧ (q : ℝ) < t + δ :=
    exists_rat_btwn (lt_add_of_pos_right t hd)
  choose round hround using hex
  let R (x y : V) := round (Q x y) + if x = y then b else 0
  have hcast (x y : V) : (R x y : ℝ) =
      (round (Q x y) : ℝ) + if x = y then (b : ℝ) else 0 := by
    by_cases heq : x = y <;> simp [R, heq]
  -- Each off-diagonal distance grows by between 2b − 2δ and 2b + 2δ.
  have hoff (x y : V) (hxy : x ≠ y) :
      gramMetric Q x y + 2 * b - 2 * δ ≤ gramDist R x y ∧
      gramDist R x y ≤ gramMetric Q x y + 2 * b + 2 * δ := by
    simp only [gramMetric, gramDist, Rat.cast_sub, Rat.cast_add, Rat.cast_mul,
      Rat.cast_ofNat, hcast, ite_true, ite_eq_right hxy]
    constructor <;> linarith only [(hround (Q x x)).1, (hround (Q x x)).2,
      (hround (Q y y)).1, (hround (Q y y)).2, (hround (Q x y)).1, (hround (Q x y)).2]
  have hdg (x : V) : gramDist R x x = 0 := by
    simp only [gramDist, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    ring
  have hqg (x : V) : gramMetric Q x x = 0 := by unfold gramMetric; ring
  have hup (x y : V) : gramDist R x y ≤ gramMetric Q x y + 2 * b + 2 * δ := by
    by_cases hxy : x = y
    · subst y
      rw [hdg, hqg]
      linarith only [hd, hmin]
    · exact (hoff x y hxy).2
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [R, hs x y, eq_comm (a := x) (b := y)]
  · intro f
    have ha (x y : V) : |Q x y - (round (Q x y) : ℝ)| ≤ δ := by
      rw [abs_sub_le_iff]
      constructor <;> linarith only [hd, (hround (Q x y)).1, (hround (Q x y)).2]
    apply (Rat.cast_nonneg (K := ℝ)).mp
    simp only [Rat.cast_sum, Rat.cast_mul, hcast]
    exact shift_psd hp hd.le hbase ha (fun x => (f x : ℝ))
  · intro x y z
    by_cases hxy : x = y
    · subst y
      simp [hdg]
    by_cases hyz : y = z
    · subst z
      simp [hdg]
    linarith only [hmin, ht x y z, hup x z, (hoff x y hxy).1, (hoff y z hyz).1]
  · intro x y
    constructor
    · by_cases hxy : x = y
      · subst y
        rw [hdg, hqg]
      · linarith only [(hoff x y hxy).1, hmin, hd]
    · linarith only [hup x y, hmax]

end SC

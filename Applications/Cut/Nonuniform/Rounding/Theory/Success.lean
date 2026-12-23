import Applications.Cut.Nonuniform.Embedding.Theory.Averages
import Applications.Cut.Nonuniform.Rounding.Theory.Sweep

/-!
A probability bound for drawing a score whose ratio is good enough to round.
Averages are uniform on a finite sample space, so no measure theory is needed.
-/

noncomputable section
open Finset
namespace SC

variable {Ω V : Type} [Fintype Ω] [Fintype V]

private theorem av_cs (X Y : Ω → ℝ) :
    (av (fun w => X w * Y w))^2 ≤ av (fun w => (X w)^2) * av (fun w => (Y w)^2) := by
  unfold av RAMLib.Random.mean
  rw [div_pow, div_mul_div_comm, sq (Fintype.card Ω : ℝ)]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq univ X Y) (by positivity)

private theorem av_weighted_cost (X : Ω → ℝ) (W : V → V → ℝ) (G : Ω → V → V → ℝ) :
    av (fun w => X w * cost W (G w)) =
      cost W (fun x y => av (fun w => X w * G w x y)) := by
  simp only [cost, mul_sum, av_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp_rw [mul_left_comm (X _) (W x y)]
  exact av_mul _ _

private theorem weighted_lower (W d : V → V → ℝ) (G : Ω → V → V → ℝ)
    (a : ℝ) (hw : ∀ x y, 0 ≤ W x y)
    (hlo : ∀ x y, a * d x y ≤ av (fun w => G w x y)) :
    a * cost W d ≤ av (fun w => cost W (G w)) := by
  simp only [cost, av_sum, av_mul, mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (hlo x y) (hw x y)

/-- Apply Cauchy–Schwarz to each pair before summing over all pairs. -/
private theorem weighted_upper (X : Ω → ℝ) (W d : V → V → ℝ) (F : Ω → V → ℝ)
    (b : ℝ) (hb : 0 < b) (hw : ∀ x y, 0 ≤ W x y) (h0 : ∀ x y, 0 ≤ d x y)
    (hhi : ∀ x y, av (fun w => (F w x - F w y)^2) ≤ b^2 * d x y ^ 2) :
    av (fun w => X w * cost W (fun x y => |F w x - F w y|)) ≤
      Real.sqrt (av fun w => (X w)^2) * b * cost W d := by
  rw [av_weighted_cost]
  simp only [cost, mul_sum]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [mul_left_comm _ (W x y)]
  refine mul_le_mul_of_nonneg_left ?_ (hw x y)
  have hX : 0 ≤ av (fun w => (X w)^2) := av_nonneg fun _ => sq_nonneg _
  have h := av_cs X (fun w => |F w x - F w y|)
  simp only [sq_abs] at h
  refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (h0 x y))
  rw [mul_pow, mul_pow, Real.sq_sqrt hX, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (hhi x y) hX)

/-- A nonnegative function with zero average vanishes on every outcome of a
finite uniform sample space. -/
private theorem zero_of_av_nonpos [Nonempty Ω] (X : Ω → ℝ) (hx : ∀ w, 0 ≤ X w)
    (h : av X ≤ 0) (w : Ω) : X w = 0 := by
  unfold av RAMLib.Random.mean at h
  rw [div_le_iff₀ (by positivity), zero_mul] at h
  exact le_antisymm ((single_le_sum (s := univ) (fun i _ => hx i) (mem_univ w)).trans h) (hx w)

/-- The test uses the full demand Y. Any lower estimate T ≤ Y, including
the clipped demand, retains at least half its guaranteed mean on success. -/
private theorem retained_demand [Nonempty Ω] (X Y T Z : Ω → ℝ) (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 < d)
    (hx : ∀ w, 0 ≤ X w) (ht : ∀ w, T w ≤ Y w)
    (hX : av X ≤ b * c) (hT : a * d ≤ av T)
    (hz : ∀ w, Z w = if 0 < Y w ∧ X w * d ≤ (2*b/a) * c * Y w then 1 else 0) :
    (a / 2) * d ≤ av (fun w => Z w * T w) := by
  let k := (2*b/a) * c
  have hk : 0 ≤ k := by unfold k; positivity
  have hpoint (w : Ω) : T w ≤ Z w * T w + (d / k) * X w := by
    have hn := mul_nonneg (div_nonneg hd.le hk) (hx w)
    rw [hz]
    split
    · rw [one_mul]
      exact le_add_of_nonneg_right hn
    · rename_i hf
      rw [zero_mul, zero_add]
      apply (ht w).trans
      rcases le_or_gt (Y w) 0 with hy | hy
      · exact hy.trans hn
      have hfail : k * Y w < X w * d := not_le.mp fun h => hf ⟨hy, h⟩
      rcases hc.eq_or_lt with hc0 | hcp
      · rw [← hc0, mul_zero] at hX
        rw [zero_of_av_nonpos X hx hX w, zero_mul] at hfail
        exact (hfail.not_ge (mul_nonneg hk hy.le)).elim
      have hp : 0 < k := by unfold k; positivity
      rw [div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm (Y w), mul_comm d]
      exact hfail.le
  have hsum := av_mono hpoint
  rw [av_add, av_mul (d / k)] at hsum
  have hcost : (d / k) * av X ≤ d * (a / 2) := by
    rw [div_mul_eq_mul_div]
    apply div_le_of_le_mul₀ hk (by positivity)
    calc
      _ ≤ d * (b * c) := mul_le_mul_of_nonneg_left hX hd.le
      _ = d * (a / 2) * k := by unfold k; field_simp
  linarith only [hT, hsum, hcost]

/-- A random score has positive demand and ratio at most `2*b/a` times the
reference ratio with probability at least `(a/(2*b))^2`. -/
theorem success {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω]
    (C D d : V → V → ℝ) (F : Ω → V → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ x y, 0 ≤ C x y) (hd : ∀ x y, 0 ≤ D x y) (h0 : ∀ x y, 0 ≤ d x y)
    (hp : 0 < cost D d)
    (hlo : ∀ x y, a*d x y ≤ av (fun w => |F w x - F w y|))
    (hhi : ∀ x y, av (fun w => (F w x - F w y)^2) ≤ b^2 * d x y ^ 2) :
    (a/(2*b))^2 ≤ av (fun w => if 0 < cost D (fun x y => |F w x - F w y|) ∧
      cost C (fun x y => |F w x - F w y|) * cost D d ≤
      (2*b/a) * cost C d * cost D (fun x y => |F w x - F w y|) then 1 else 0) := by
  let X (w : Ω) := cost C (fun x y => |F w x - F w y|)
  let Y (w : Ω) := cost D (fun x y => |F w x - F w y|)
  let Z (w : Ω) : ℝ :=
    if 0 < Y w ∧ X w * cost D d ≤ (2*b/a) * cost C d * Y w then 1 else 0
  have hX : av X ≤ b * cost C d := by
    simpa only [one_pow, av_const, Real.sqrt_one, one_mul] using
      weighted_upper (fun _ => 1) C d F b hb hc h0 hhi
  have hlo' := retained_demand X Y Y Z a b (cost C d) (cost D d) ha hb
    (cost_nonneg hc h0) hp (fun _ => cost_nonneg hc fun _ _ => abs_nonneg _)
    (fun _ => le_rfl) hX
    (weighted_lower D d (fun w x y => |F w x - F w y|) a hd hlo) (fun _ => rfl)
  have hhi' := weighted_upper Z D d F b hb hd h0 hhi
  have hz (w : Ω) : (Z w)^2 = Z w := by unfold Z; split <;> norm_num
  simp only [hz] at hhi'
  have h := (mul_le_mul_iff_left₀ hp).mp (hlo'.trans hhi')
  have hprob : 0 ≤ av Z := av_nonneg fun w => by unfold Z; split <;> norm_num
  have hr : a / (2*b) ≤ Real.sqrt (av Z) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [h])
  exact ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hr).trans_eq (Real.sq_sqrt hprob)

private theorem capped_le (D : V → V → ℝ) (hd : ∀ x y, 0 ≤ D x y) (g d : V → V → ℝ) :
    cost D (fun x y => min (g x y) (d x y)) ≤ min (cost D g) (cost D d) := by
  refine le_min ?_ ?_
  · exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (min_le_left _ _) (hd x y)
  · exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (min_le_right _ _) (hd x y)

/-- A lower bound on the truncated first moment gives success probability
at least `a/2`, regardless of the size of `b`. -/
theorem truncated_success {V Ω : Type} [Fintype V] [Fintype Ω] [Nonempty Ω]
    (C D d : V → V → ℝ) (F : Ω → V → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : ∀ x y, 0 ≤ C x y) (hd : ∀ x y, 0 ≤ D x y) (h0 : ∀ x y, 0 ≤ d x y)
    (hp : 0 < cost D d)
    (hlo : ∀ x y, a*d x y ≤ av (fun w => min |F w x - F w y| (d x y)))
    (hhi : ∀ x y, av (fun w => (F w x - F w y)^2) ≤ b^2 * d x y ^ 2) :
    a/2 ≤ av (fun w => if 0 < cost D (fun x y => |F w x - F w y|) ∧
      cost C (fun x y => |F w x - F w y|) * cost D d ≤
      (2*b/a) * cost C d * cost D (fun x y => |F w x - F w y|) then 1 else 0) := by
  let g (w : Ω) (x y : V) := |F w x - F w y|
  let X (w : Ω) := cost C (g w)
  let Y (w : Ω) := cost D (g w)
  let T (w : Ω) := cost D (fun x y => min (g w x y) (d x y))
  let Z (w : Ω) : ℝ :=
    if 0 < Y w ∧ X w * cost D d ≤ (2*b/a) * cost C d * Y w then 1 else 0
  have hX : av X ≤ b * cost C d := by
    simpa only [one_pow, av_const, Real.sqrt_one, one_mul] using
      weighted_upper (fun _ => 1) C d F b hb hc h0 hhi
  have hT : a * cost D d ≤ av T :=
    weighted_lower D d (fun w x y => min (g w x y) (d x y)) a hd hlo
  have hcap (w : Ω) : T w ≤ min (Y w) (cost D d) := capped_le D hd (g w) d
  have hl := retained_demand X Y T Z a b (cost C d) (cost D d) ha hb
    (cost_nonneg hc h0) hp (fun _ => cost_nonneg hc fun _ _ => abs_nonneg _)
    (fun w => (le_min_iff.mp (hcap w)).1) hX hT (fun _ => rfl)
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [mul_comm (av _), ← av_mul]
  refine hl.trans (av_mono fun w => ?_)
  rw [mul_comm (cost D d)]
  exact mul_le_mul_of_nonneg_left (le_min_iff.mp (hcap w)).2 (by unfold Z; split <;> norm_num)

end SC

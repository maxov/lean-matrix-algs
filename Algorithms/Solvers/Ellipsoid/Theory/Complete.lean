module

public import Algorithms.Solvers.Ellipsoid.Theory.Step
public import Algorithms.Solvers.Ellipsoid.Theory.Interior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Failure to find an accepted point precludes a retained ball
at the chosen scale. It need not imply infeasibility. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
open Matrix
variable {d b N : ℕ} {R : ℚ} {ρ : ℝ} {K : (Fin d → ℝ) → Prop}
    {v : Fin d → ℝ} {oracle : Oracle d} {e : State d}

/-- A local bound on unsuccessful central cuts, starting from any
orientation with positive determinant. -/
theorem run_failure (hd : 0 < d) (pos : 0 < e.linear.det) (rp : 0 < ρ)
    (sep : Separates oracle K)
    (inside : ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 → K x ∧ e.Contains x)
    (miss : run oracle N e = none) :
    (d:ℝ) * Real.log ρ + N * (3*(rate d : ℝ)/8) ≤
      Real.log e.linear.det := by
  induction N generalizing e with
  | zero =>
    simpa using State.log_lower pos rp (v := v) fun x hx => (inside x hx).2
  | succ n ih =>
    rw [run] at miss
    cases cut : oracle e.center with
    | none => simp [cut] at miss
    | some a =>
      have vk := (inside v (by rw [sub_self,zero_dotProduct]; exact sq_nonneg ρ)).1
      have ne := (sep _ _ cut v vk).1
      obtain ⟨p,less⟩ := State.progress hd pos ne
      have stay (x) (hx : (x-v) ⬝ᵥ (x-v) ≤ ρ^2) : K x ∧ (e.step a).Contains x := by
        obtain ⟨kx,ex⟩ := inside x hx
        exact ⟨kx,ex.step hd pos ne (sep _ _ cut x kx).2⟩
      have old := ih p stay (by simpa [cut] using miss)
      rw [Nat.cast_succ]
      linarith only [less,old]

private theorem enough (hd : 0 < d) (pos : 0 < R) (rp : 0 < ρ)
    (scale : (R:ℝ) ≤ 2^b * ρ) :
    Real.log (initial d R).linear.det <
      (d:ℝ)*Real.log ρ + iterations d b * (3*(rate d : ℝ)/8) := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have log_two : Real.log 2 ≤ 3/4 := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ (9/8)^6 by norm_num)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8)]
  have hs := Real.log_le_log (Rat.cast_pos.mpr pos) scale
  rw [Real.log_mul (by positivity) rp.ne',Real.log_pow] at hs
  have hb := mul_le_mul_of_nonneg_left log_two (Nat.cast_nonneg (α := ℝ) b)
  have hl := mul_le_mul_of_nonneg_left (show Real.log (R:ℝ) ≤ b * (3/4) + Real.log ρ by linarith) dp.le
  have pay : (iterations d b : ℝ) * (3*(rate d : ℝ)/8) = 3*(d:ℝ)*(b+1)/4 := by
    unfold iterations rate denominator
    push_cast
    field_simp
    ring
  rw [initial_det,Real.log_pow,pay]
  linarith only [hl,dp]

/-- Failure after a sufficient number of queries rules out an inner
ball in the intersection of the target and the initial ball. -/
theorem solve_no_ball (hd : 0 < d) (pos : 0 < R) (rp : 0 < ρ)
    (scale : (R:ℝ) ≤ 2^b * ρ) (sep : Separates oracle K)
    (budget : iterations d b ≤ N) (miss : solve oracle R N = none) :
    ¬ ∃ v, ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 → K x ∧ x ⬝ᵥ x ≤ (R:ℝ)^2 := by
  rintro ⟨v,inside⟩
  have ip : 0 < (initial d R).linear.det := by
    rw [initial_det]
    exact pow_pos (Rat.cast_pos.mpr pos) _
  have h := run_failure hd ip rp sep (v := v) (N := N) (fun x hx =>
    ⟨(inside x hx).1,initial_contains pos (inside x hx).2⟩) miss
  have bp := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr budget)
    (show 0 ≤ 3*(rate d : ℝ)/8 by have := (rate_spec hd).1; positivity)
  exact (not_lt_of_ge (le_trans (add_le_add_right bp _) h)) (enough hd pos rp scale)

/-- A target containing the indicated ball is accepted in a number
of queries polynomial in dimension and the radius-ratio exponent. -/
theorem solve_complete (hd : 0 < d) (pos : 0 < R) (rp : 0 < ρ)
    (scale : (R:ℝ) ≤ 2^b * ρ) (sep : Separates oracle K)
    (inside : ∀ x, (x-v) ⬝ᵥ (x-v) ≤ ρ^2 → K x ∧ x ⬝ᵥ x ≤ (R:ℝ)^2) :
    ∃ c, solve oracle R (iterations d b) = some c := by
  cases h : solve oracle R (iterations d b) with
  | none => exact False.elim (solve_no_ball hd pos rp scale sep le_rfl h ⟨v,inside⟩)
  | some c => exact ⟨c,rfl⟩

end MatrixAlgorithms.Ellipsoid

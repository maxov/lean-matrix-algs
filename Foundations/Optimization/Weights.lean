module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Multiplicative weights with signed gains and early termination.
The oracle may return a certificate instead of an action. Only the
current weights and a running average are needed. -/
@[expose] public section
noncomputable section
namespace RAMLib.Weights
open Finset
variable {I X Y : Type} [Fintype I]

def update (η : ℝ) (w g : I → ℝ) (i : I) := w i * (1 + η * g i)

def play (reply : (I → ℝ) → Y ⊕ X) (gain : X → I → ℝ)
    (mix : ℕ → X → X → X) (initial : X) (η : ℝ) : ℕ → Y ⊕ ((I → ℝ) × X)
  | 0 => .inr (fun _ => 1,initial)
  | n+1 => match play reply gain mix initial η n with
    | .inl y => .inl y
    | .inr (w,z) => match reply w with
      | .inl y => .inl y
      | .inr x => .inr (update η w (gain x),mix n z x)

omit [Fintype I] in
theorem play_stopped {reply : (I → ℝ) → Y ⊕ X} {gain : X → I → ℝ}
    {mix : ℕ → X → X → X} {initial : X} {η : ℝ} {i j : ℕ} {y : Y}
    (done : play reply gain mix initial η i = .inl y) (le : i ≤ j) :
    play reply gain mix initial η j = .inl y := by
  induction le with
  | refl => exact done
  | step _ ih => rw [play,ih]

variable {η : ℝ} {w g : I → ℝ}

omit [Fintype I] in
theorem log_growth {x : ℝ} (lo : 0 < η) (hi : η ≤ 1/2) (hx : |x| ≤ 1) :
    0 < 1+η*x ∧ η*x - 2*η^2 ≤ Real.log (1+η*x) := by
  have h : |η*x| ≤ η := by
    rw [abs_mul,abs_of_pos lo]
    exact mul_le_of_le_one_right lo.le hx
  have m := (abs_le.mp h).1
  have pos : 0 < 1+η*x := by linarith
  have b := Real.log_le_sub_one_of_pos (inv_pos.mpr pos)
  rw [Real.log_inv] at b
  have c := mul_le_mul_of_nonneg_right b pos.le
  rw [sub_mul,inv_mul_cancel₀ pos.ne',one_mul] at c
  have sq : (η*x)^2 ≤ η^2 := by
    rw [← sq_abs]
    gcongr
  refine ⟨pos,(mul_le_mul_iff_left₀ pos).mp ?_⟩
  nlinarith [mul_nonneg (sq_nonneg η) (show 0 ≤ 1+2*(η*x) by linarith)]

theorem total_update (lo : 0 < η) (score : ∑ i, w i * g i ≤ 0) :
    ∑ i, update η w g i ≤ ∑ i, w i := by
  simp only [update,mul_add,mul_one,mul_left_comm (w _) η,sum_add_distrib,← mul_sum]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos lo.le score)

variable (reply : (I → ℝ) → Y ⊕ X) (gain : X → I → ℝ)
    (mix : ℕ → X → X → X) (initial : X) (good : X → Prop) (cert : Y → Prop)

structure Rules : Prop where
  respond : ∀ w, (∀ i, 0 < w i) →
    match reply w with
    | .inl y => cert y
    | .inr x => good x ∧ (∀ i, |gain x i| ≤ 1) ∧ ∑ i, w i * gain x i ≤ 0
  valid : ∀ n z x, (n ≠ 0 → good z) → good x → good (mix n z x)
  affine : ∀ (n : ℕ) z x i, ((n:ℝ)+1)*gain (mix n z x) i = n*gain z i + gain x i

variable {reply gain mix good cert}

theorem Rules.invariant (rule : Rules reply gain mix good cert) (lo : 0 < η)
    (hi : η ≤ 1/2) (n : ℕ) :
    match play reply gain mix initial η n with
    | .inl y => cert y
    | .inr (w,z) => (n ≠ 0 → good z) ∧ (∀ i, 0 < w i) ∧ (∑ i, w i) ≤ Fintype.card I ∧
      ∀ i, η*(n*gain z i) - n*(2*η^2) ≤ Real.log (w i) := by
  induction n with
  | zero => simp [play]
  | succ n ih =>
    rw [play]
    generalize play reply gain mix initial η n = res at ih ⊢
    rcases res with y|⟨w,z⟩
    · exact ih
    obtain ⟨ok,pos,total,bound⟩ := ih
    have move := rule.respond w pos
    dsimp only
    generalize reply w = ans at move ⊢
    rcases ans with y|x
    · exact move
    obtain ⟨gx,rng,score⟩ := move
    have h (i) := log_growth lo hi (rng i)
    refine ⟨fun _ => rule.valid n z x ok gx,fun i => mul_pos (pos i) (h i).1,
      (total_update lo score).trans total,fun i => ?_⟩
    rw [update,Real.log_mul (pos i).ne' (h i).1.ne',Nat.cast_succ,rule.affine]
    linarith [bound i,(h i).2]

def rounds (bits T : ℕ) := 8*bits*T^2

theorem Rules.solve (rule : Rules reply gain mix good cert)
    {bits T : ℕ} (enough : Fintype.card I ≤ 2^bits) (bp : 0 < bits) (tp : 0 < T) :
    match play reply gain mix initial (1/(4*T)) (rounds bits T) with
    | .inl y => cert y
    | .inr (_,z) => good z ∧ ∀ i, gain z i ≤ 1/T := by
  have t1 : (1:ℝ) ≤ T := by exact_mod_cast tp
  have h := rule.invariant initial (by positivity : 0 < 1/(4*(T:ℝ)))
    (by rw [div_le_iff₀ (by positivity)]; linarith) (rounds bits T)
  generalize play reply gain mix initial (1/(4*T)) (rounds bits T) = res at h ⊢
  rcases res with y|⟨w,z⟩
  · exact h
  obtain ⟨ok,pos,tot,bd⟩ := h
  refine ⟨ok (by unfold rounds; positivity),fun i => ?_⟩
  have le := (single_le_sum (fun j _ => (pos j).le) (mem_univ i)).trans tot
  have bound := Real.log_le_log (pos i) (le.trans
    (show (Fintype.card I:ℝ) ≤ 2^bits by exact_mod_cast enough))
  rw [Real.log_pow] at bound
  have ub := bound.trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))
  have main := (bd i).trans ub
  unfold rounds at main
  push_cast at main
  field_simp at main ⊢
  nlinarith

end RAMLib.Weights

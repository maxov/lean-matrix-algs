module

public import Algorithms.Foundations.Probability.Cube
public import Mathlib.Data.Fin.Tuple.Basic

/-! Multiplicative potential decay for adaptive processes supplied
with a fixed-length tape of independent uniform finite draws. -/
@[expose] public section
noncomputable section
namespace SC
open Finset
variable {S Ω : Type} [Fintype Ω] {n : ℕ}

theorem av_cons (f : (Fin (n+1) → Ω) → ℝ) :
    av f = av (fun a => av (fun t => f (Fin.cons a t))) :=
  RAMLib.Random.Batch.mean_cons f

def play (step : S → Ω → S) : (n : ℕ) → S → (Fin n → Ω) → S
  | 0,s,_ => s
  | n+1,s,t => play step n (step s (t 0)) (Fin.tail t)

variable {step : S → Ω → S} {I : ℕ → S → Prop} {i : ℕ} {s : S}

omit [Fintype Ω] in
theorem play_invariant (stable : ∀ i s, I i s → ∀ a, I (i+1) (step s a))
    (initial : I i s) (t : Fin n → Ω) : I (i+n) (play step n s t) := by
  induction n generalizing i s with
  | zero => exact initial
  | succ n ih =>
    rw [play,show i+n.succ = i+1+n by omega]
    exact ih (stable i s initial _) _

/-- Sum the observed costs along the very same trajectory as `play`. -/
def playCost (step : S → Ω → S) (cost : S → Ω → ℕ) :
    (n : ℕ) → S → (Fin n → Ω) → ℕ
  | 0,_,_ => 0
  | n+1,s,t => cost s (t 0) + playCost step cost n (step s (t 0)) (Fin.tail t)

omit [Fintype Ω] in
theorem playCost_le {cost : S → Ω → ℕ} {budget : ℕ}
    (stable : ∀ i s, I i s → ∀ a, I (i+1) (step s a))
    (price : ∀ i s, I i s → ∀ a, cost s a ≤ budget)
    (initial : I i s) (t : Fin n → Ω) :
    playCost step cost n s t ≤ n * budget := by
  induction n generalizing i s with
  | zero => simp [playCost]
  | succ n ih =>
    rw [playCost,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih (stable i s initial _) _) (price i s initial _)

theorem av_play [Nonempty Ω] {P : S → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (stable : ∀ i s, I i s → ∀ a, I (i+1) (step s a))
    (decay : ∀ i s, I i s → av (fun a => P (step s a)) ≤ r * P s)
    (initial : I i s) (n : ℕ) :
    av (fun t => P (play step n s t)) ≤ r^n * P s := by
  induction n generalizing i s with
  | zero => simp [play]
  | succ n ih =>
    rw [av_cons]
    simp only [play,Fin.cons_zero,Fin.tail_cons]
    apply (av_mono (fun a => ih (stable _ _ initial a))).trans
    rw [av_mul,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (decay _ _ initial) (pow_nonneg hr _)

/-- A block of reciprocal-rate steps halves the potential. -/
theorem decay_half (m : ℕ) (hm : 1 ≤ m) :
    (1-1/(m:ℝ))^m * 2 ≤ 1 := by
  have h : (1:ℝ) ≤ m := by exact_mod_cast hm
  let r := 1/(m:ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have le : r ≤ 1 := (div_le_one (by positivity : (0:ℝ) < m)).mpr h
  have bern : 2 ≤ (1+r)^m := by
    apply le_trans _ (one_add_mul_le_pow (by linarith : -2 ≤ r) _)
    unfold r
    rw [mul_one_div,div_self (by positivity : (m:ℝ) ≠ 0)]
    norm_num
  apply le_trans (mul_le_mul_of_nonneg_left bern (pow_nonneg (sub_nonneg.mpr le) m))
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr le) (by positivity)) (by nlinarith [sq_nonneg r])

end SC

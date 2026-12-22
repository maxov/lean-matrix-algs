module
public import AlgorithmMath.Foundations.Probability.Radix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A Bellman bound for exact interval samplers. Each unresolved cell
pays for another digit. A hit may start an arbitrary adaptive computation.
The continuation can depend on the selected bin, and its price need not be
uniform. The bound is independent of the execution horizon. -/
@[expose] public section
namespace RAMLib.Random.Partition
open Finset
noncomputable section

variable {β : Type} [Fintype β] {P : Partition β} {D R : ℕ} {fee : ℝ}
    {f : β → ℝ}

def reserve (β : Type) [Fintype β] (fee : ℝ) (D : ℕ) :=
  fee * (Fintype.card β * (4/(D:ℝ)))

private theorem amortize (hd : 0 < D) (hr : 1 < R) (nn : 0 ≤ fee) :
    fee * (Fintype.card β * (2/(D:ℝ))) + reserve β fee (D*R) ≤ reserve β fee D := by
  have le : (2:ℝ) ≤ R := by exact_mod_cast hr
  have h : 4/((D:ℝ)*R) ≤ 2/D := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α := ℝ) D)]
  unfold reserve
  rw [Nat.cast_mul,← mul_add,← mul_add]
  gcongr
  exact (add_le_add le_rfl h).trans_eq (by ring)

theorem one_level (hd : 0 < D) (hr : 1 < R) (nn : 0 ≤ fee)
    (g : Fin D → ℝ) (h : Fin (D*R) → ℝ)
    (step : ∀ j, P.certify j = none →
      g j ≤ fee + mean (fun a : Fin R => P.value f h (extend j a))) :
    mean (P.value f g) + reserve β fee (D*R) ≤
      mean (P.value f h) + reserve β fee D := by
  let : NeZero D := ⟨hd.ne'⟩
  let : NeZero R := ⟨by omega⟩
  let extra := fun j : Fin D => if (P.certify j).isNone then (1:ℝ) else 0
  have localBound (j : Fin D) : P.value f g j ≤
      mean (fun a : Fin R => P.value f h (extend j a)) + fee * extra j := by
    unfold extra
    cases e : P.certify j with
    | none =>
      rw [value,e]
      simpa only [Option.isNone_none,ite_true,mul_one,add_comm] using step j e
    | some i =>
      simp only [value,e,P.extend_cert e,mean_const,Option.isNone_some,Bool.false_eq_true,
        ite_false,mul_zero,add_zero,le_refl]
  have le := mean_mono localBound
  rw [mean_add,extend_mean,mean_scale] at le
  have paid := mul_le_mul_of_nonneg_left (P.unresolved hd) nn
  exact (add_le_add_left le _).trans (by
    rw [add_assoc]
    exact add_le_add le_rfl ((add_le_add_left paid _).trans (amortize hd hr nn)))

/-- The budget argument indexes the maximum remaining number of requests.
The transition is only required on cells still awaiting a digit. -/
theorem continuation (hr : 1 < R) (nn : 0 ≤ fee) (pos : ∀ i, 0 ≤ f i)
    (g : ℕ → {d : ℕ} → Fin d → ℝ)
    (stop : ∀ {d} (j : Fin d), P.certify j = none → g 0 j ≤ 0)
    (step : ∀ t {d} (j : Fin d), P.certify j = none →
      g (t+1) j ≤ fee + mean (fun a : Fin R => P.value f (g t) (extend j a)))
    (t : ℕ) (hd : 0 < D) :
    mean (P.value f (g t (d := D))) ≤ P.payoff f + reserve β fee D := by
  induction t generalizing D with
  | zero =>
    have nonneg : 0 ≤ reserve β fee D := by unfold reserve; positivity
    exact (P.stopped hd f pos (g 0) stop).trans (le_add_of_nonneg_right nonneg)
  | succ t ih =>
    have paid := one_level hd hr nn (g (t+1)) (g t) (fun j => step t j)
    have rest := ih (D := D*R) (by have := Nat.zero_lt_of_lt hr; positivity)
    linarith

/-- A first draw from a large grid can use cheap indexed lookup. The
expensive continuation is paid only on the unresolved fraction. -/
theorem first_digit (hr : 1 < R) (nn : 0 ≤ fee) (pos : ∀ i, 0 ≤ f i)
    (g : ℕ → {d : ℕ} → Fin d → ℝ)
    (stop : ∀ {d} (j : Fin d), P.certify j = none → g 0 j ≤ 0)
    (step : ∀ t {d} (j : Fin d), P.certify j = none →
      g (t+1) j ≤ fee + mean (fun a : Fin R => P.value f (g t) (extend j a)))
    (t : ℕ) (hd : 0 < D) (u : Fin D → ℝ) (extra : ℝ) (he : 0 ≤ extra)
    (hit : ∀ j i, P.certify j = some i → u j ≤ f i)
    (miss : ∀ j, P.certify j = none → u j ≤ extra + g t j) :
    mean u ≤ P.payoff f + reserve β fee D + extra * (Fintype.card β * (2/(D:ℝ))) := by
  have le : mean u ≤ mean (fun j : Fin D =>
      P.value f (g t) j + extra * (if (P.certify j).isNone then (1:ℝ) else 0)) := by
    refine mean_mono fun j => ?_
    unfold value
    cases e : P.certify j with
    | none => simpa [add_comm] using miss j e
    | some i => simpa using hit j i e
  rw [mean_add,mean_scale] at le
  exact le.trans (add_le_add (continuation hr nn pos g stop step t hd)
    (mul_le_mul_of_nonneg_left (P.unresolved hd) he))

/-- An upper bound on the continuation after an unresolved prefix.
Only the real interval endpoints need to be retained at run time. -/
def debt (P : Partition β) (R : ℕ) (fee : ℝ) (f : β → ℝ) :
    ℕ → {d : ℕ} → Fin d → ℝ
  | 0, _, _ => 0
  | t+1, _, j => fee + mean fun a : Fin R => P.value f (P.debt R fee f t) (extend j a)

theorem debt_nonneg (nn : 0 ≤ fee) (pos : ∀ i, 0 ≤ f i) (t : ℕ) (j : Fin D) :
    0 ≤ P.debt R fee f t j := by
  induction t generalizing D with
  | zero => exact le_rfl
  | succ t ih =>
    rw [debt]
    refine add_nonneg nn (div_nonneg (sum_nonneg fun a _ => ?_) (Nat.cast_nonneg _))
    unfold value
    split
    · exact pos _
    exact ih _

theorem debt_bound (hr : 1 < R) (nn : 0 ≤ fee) (pos : ∀ i, 0 ≤ f i)
    (t : ℕ) (hd : 0 < D) :
    mean (P.value f (P.debt R fee f t (d := D))) ≤ P.payoff f + reserve β fee D :=
  continuation hr nn pos (P.debt R fee f) (fun _ _ => le_rfl) (fun _ {_} _ _ => le_rfl) t hd

end
end RAMLib.Random.Partition

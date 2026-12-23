module

public import Algorithms.Foundations.Arithmetic.Bisection
public import Algorithms.Foundations.Probability.Weighted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Inverse transform sampling with an approximate cumulative probability.
The approximation can be nonmonotone. Binary search still brackets the
ticket, and only the true cumulative distribution must be monotone. -/
@[expose] public section
namespace RAMLib.Random.InverseCDF
open Finset
noncomputable section
variable {d R : ℕ} {ε : ℝ} {p : Fin d → ℝ}

def test (d : ℕ) (f : ℕ → ℝ) (j : Fin R) (i : ℕ) :=
  if i = 0 then false else if i = d then true else decide (point j < f i)

theorem bracket (hd : 0 < d) (f : ℕ → ℝ) (j : Fin R) :
    let t := test d f j
    let i := bisect t (Nat.clog 2 d) 0 d
    i < d ∧ t i = false ∧ t (i+1) = true :=
  (bisect_spec (test := test d f j) (k := Nat.clog 2 d) rfl
    (by simp [test,hd.ne']) hd (by simpa using Nat.le_pow_clog (by decide : 1 < 2) d)).2

def draw (hd : 0 < d) (f : ℕ → ℝ) (j : Fin R) : Fin d :=
  ⟨_,(bracket hd f j).1⟩

theorem interior (hd : 0 < d) (nn : ∀ i, 0 ≤ p i) {f : ℕ → ℝ}
    (accuracy : ∀ i, 0 < i → i < d → |f i - cumulative p i| ≤ ε)
    (i : Fin d) (j : Fin R) (lo : cumulative p i + ε ≤ point j)
    (hi : point j < cumulative p (i.val+1) - ε) : draw hd f j = i := by
  let x := draw hd f j
  have left : test d f j x = false := (bracket hd f j).2.1
  have right : test d f j (x.val+1) = true := (bracket hd f j).2.2
  apply Fin.ext
  change x.val = i.val
  rcases lt_trichotomy x.val i.val with h|h|h
  · have le : x.val+1 < d := by omega
    have a := (abs_le.mp (accuracy (x.val+1) (by omega) le)).2
    have b := cumulative_mono nn (show x.val+1 ≤ i.val by omega)
    simp only [test,Nat.succ_ne_zero,le.ne,↓reduceIte,decide_eq_true_eq] at right
    linarith
  · exact h
  have pos : 0 < x.val := by omega
  have a := (abs_le.mp (accuracy x pos x.isLt)).1
  have b := cumulative_mono nn (show i.val+1 ≤ x.val by omega)
  simp only [test,pos.ne',x.isLt.ne,↓reduceIte,decide_eq_false_iff_not,not_lt] at left
  linarith

/-- Charge the two endpoint errors and two grid cells per possible value.
The bound composes with independent product sampling via `Covers.batch`. -/
theorem covers (hd : 0 < d) (hr : 0 < R) (nn : ∀ i, 0 ≤ p i) (sum : ∑ i, p i = 1)
    (he : 0 ≤ ε) {f : ℕ → ℝ} (accuracy : ∀ i, 0 < i → i < d → |f i - cumulative p i| ≤ ε) :
    Covers (draw hd f (R := R)) p (d * (2*ε + 2/(R:ℝ))) := by
  conv => rhs; lhs; rw [← Fintype.card_fin d]
  apply Covers.of_loss (by positivity) sum nn
  intro i
  have width := cumulative_step p i
  by_cases h : cumulative p i + ε ≤ cumulative p (i.val+1) - ε
  · let I : Bin := ⟨cumulative p i + ε,cumulative p (i.val+1) - ε,
      add_nonneg (sum_nonneg fun j _ => by split; exact nn j; exact le_rfl) he,h,
      (sub_le_self _ he).trans ((cumulative_mono nn i.isLt).trans_eq (by simpa [cumulative] using sum))⟩
    have loss := I.lower (draw hd f) i hr (fun j hj =>
      interior hd nn accuracy i j hj.1 ((point_lt j).trans_le hj.2))
    change cumulative p (i.val+1) - ε - (cumulative p i + ε) ≤ _ at loss
    linarith
  have z := mass_nonneg (draw hd f (R := R)) i
  linarith [show 0 ≤ 2/(R:ℝ) by positivity]

end
end RAMLib.Random.InverseCDF

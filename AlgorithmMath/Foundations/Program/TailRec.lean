module

public import Mathlib.Data.Nat.Basic

/-! Tail recursion with a mathematical stopping test. The rank is a proof
device and need not be stored, evaluated or bounded by a machine word. -/
@[expose] public section
namespace RAMLib

structure TailRec (α : Type*) where
  more : α → Bool
  next : α → α
  rank : α → ℕ
  decrease : ∀ a, more a = true → rank (next a) < rank a

namespace TailRec
variable {α : Type*} (r : TailRec α)

def finish (a : α) : α :=
  if _h : r.more a then finish (r.next a) else a
termination_by r.rank a
decreasing_by exact r.decrease a _h

/-- Sum a charge over exactly the visited, nonterminal states. -/
def total (charge : α → ℕ) (a : α) : ℕ :=
  if _h : r.more a then charge a + total charge (r.next a) else 0
termination_by r.rank a
decreasing_by exact r.decrease a _h

theorem stops (a : α) : r.more (r.finish a) = false := by
  induction a using finish.induct r with
  | case1 a h ih => rwa [finish,dite_eq_left h]
  | case2 a h => simp [finish,h]

theorem invariant (P : α → Prop) (keep : ∀ a, r.more a = true → P a → P (r.next a))
    (a : α) (h : P a) : P (r.finish a) := by
  induction a using finish.induct r with
  | case1 a go ih => rw [finish,dite_eq_left go]; exact ih (keep a go h)
  | case2 a done => rwa [finish,dite_eq_right done]

/-- Telescope credits along the actual trajectory, retaining the final balance. -/
theorem amortized (charge allowance credit : α → ℕ)
    (pay : ∀ a, r.more a = true →
      charge a + credit (r.next a) ≤ allowance a + credit a) (a : α) :
    r.total charge a + credit (r.finish a) ≤ r.total allowance a + credit a := by
  induction a using finish.induct r with
  | case1 a h ih =>
    rw [total.eq_1 r charge a,total.eq_1 r allowance a,finish,dite_eq_left h,dite_eq_left h,dite_eq_left h]
    have := pay a h
    omega
  | case2 a h => simp [total,finish,h]

theorem bounded (charge : α → ℕ) (C : ℕ) (bound : ∀ a, r.more a = true → charge a ≤ C) (a : α) :
    r.total charge a ≤ r.rank a * C := by
  induction a using finish.induct r with
  | case1 a h ih =>
    rw [total,dite_eq_left h]
    apply le_trans _ (Nat.mul_le_mul_right C (r.decrease a h))
    rw [Nat.succ_mul]
    have := bound a h
    omega
  | case2 a h => simp [total,h]

end TailRec
end RAMLib

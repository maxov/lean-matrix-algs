module
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.Ring

/-! Compose explicit bounds on instruction counts without expanding
the underlying polynomial. Track the base-two exponent of the leading
constant and the degree separately. -/
@[expose] public section
namespace RAMLib

def PowerBound (b x k d : ℕ) : Prop := x ≤ 2^k*b^d

namespace PowerBound
variable {b x y k d l e : ℕ}

theorem base (b : ℕ) : PowerBound b b 0 1 := by simp [PowerBound]

theorem const (b : ℕ) {c k : ℕ} (h : c ≤ 2^k) : PowerBound b c k 0 := by
  simpa [PowerBound] using h

theorem exactPower (b k d : ℕ) : PowerBound b (2^k*b^d) k d := le_rfl

theorem weaken (h : PowerBound b x k d) (pos : 0 < b) (left : k ≤ l) (right : d ≤ e) :
    PowerBound b x l e :=
  Nat.le_trans h (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) left)
    (Nat.pow_le_pow_right pos right))

theorem mul (h : PowerBound b x k d) (g : PowerBound b y l e) :
    PowerBound b (x*y) (k+l) (d+e) := by
  unfold PowerBound at *
  rw [pow_add,pow_add,mul_mul_mul_comm (2^k)]
  exact Nat.mul_le_mul h g

theorem pow (h : PowerBound b x k d) (n : ℕ) :
    PowerBound b (x^n) (k*n) (d*n) := by
  unfold PowerBound at *
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left h _

theorem add (h : PowerBound b x k d) (g : PowerBound b y l e) (pos : 0 < b) :
    PowerBound b (x+y) (max k l+1) (max d e) := by
  have p := h.weaken pos (le_max_left k l) (le_max_left d e)
  have q := g.weaken pos (le_max_right k l) (le_max_right d e)
  unfold PowerBound at *
  rw [pow_succ,mul_comm _ 2,mul_assoc,two_mul]
  exact Nat.add_le_add p q

theorem absorb (h : PowerBound b x k d) (wide : 2 ≤ b) : x ≤ b^(k+d) := by
  rw [pow_add]
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left wide _))

theorem subst (h : PowerBound b x k d) {w : ℕ} (g : PowerBound w b l e) :
    PowerBound w x (k+l*d) (e*d) := by
  have coef := const w (le_refl (2^k))
  have lim := coef.mul (g.pow d)
  rw [zero_add] at lim
  exact Nat.le_trans h lim

end PowerBound
end RAMLib

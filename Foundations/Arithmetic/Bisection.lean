module
public import Mathlib.Data.Nat.Log

/-! Find adjacent inputs with different answers in at most one query
per level. Monotonicity is only needed to make the boundary unique. -/
@[expose] public section
namespace RAMLib

def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    let mid := (lo+hi)/2
    if test mid then bisect test k lo mid else bisect test k mid hi

theorem bisect_spec {test : ℕ → Bool} {k lo hi : ℕ} (left : test lo = false)
    (right : test hi = true) (lt : lo < hi) (room : hi-lo ≤ 2^k) :
    let i := bisect test k lo hi
    lo ≤ i ∧ i < hi ∧ test i = false ∧ test (i+1) = true := by
  induction k generalizing lo hi with
  | zero =>
    rw [Nat.pow_zero] at room
    exact ⟨le_rfl,lt,left,by rwa [show bisect test 0 lo hi + 1 = hi from
      show lo+1 = hi by omega]⟩
  | succ k ih =>
    rw [Nat.pow_succ] at room
    simp only [bisect]
    split
    next h =>
      have ne : lo ≠ (lo+hi)/2 := by rintro eq; rw [← eq,left] at h; contradiction
      obtain ⟨a,b,c⟩ := ih left h (by omega) (by omega)
      exact ⟨a,by omega,c⟩
    next h =>
      obtain ⟨a,b,c⟩ := ih (Bool.eq_false_iff.mpr h) right (by omega) (by omega)
      exact ⟨by omega,b,c⟩

end RAMLib

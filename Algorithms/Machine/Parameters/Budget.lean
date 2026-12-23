module
public import Algorithms.Machine.RAM.Growth

/-! A common scale for fixed programs that evaluate parameters.
The same constant can be increased to cover more registers, a larger
minimum word width and a higher polylogarithmic time bound. -/
@[expose] public section
namespace RAMLib.Parameters
open Growth
variable {α : Type} {size f : α → ℕ} {i j k n w : ℕ}

def width (n k : ℕ) := k*(n.log2+1)
def time (n k : ℕ) := (n.log2+2)^k

theorem width_mono (le : i ≤ j) : width n i ≤ width n j :=
  Nat.mul_le_mul_right _ le

theorem time_mono (le : i ≤ j) : time n i ≤ time n j :=
  Nat.pow_le_pow_right (Nat.succ_pos _) le

theorem one_le_time : 1 ≤ time n k := Nat.pow_pos (Nat.succ_pos _)

theorem time_add (a : i < k) (b : j < k) : time n i + time n j ≤ time n k := by
  apply le_trans (Nat.add_le_add (time_mono (le_max_left i j)) (time_mono (le_max_right i j)))
  rw [← Nat.mul_two]
  apply le_trans _ (time_mono (Nat.succ_le_of_lt (max_lt a b)))
  unfold time
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul_left _ (by omega)

theorem time_mul (a : i+j ≤ k) : time n i * time n j ≤ time n k := by
  unfold time
  rw [← Nat.pow_add]
  exact time_mono a

theorem const_le_time (a : i ≤ k) : i ≤ time n k :=
  a.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ n.log2+2) _))

theorem bits_le_time (a : 0 < k) : n.log2+1 ≤ time n k :=
  le_trans (by simp [time]) (time_mono (i := 1) a)

theorem fits (h : Polynomial size f) :
    ∃ k, ∀ x w, width (size x) k ≤ w → f x < 2^w := by
  obtain ⟨k,h⟩ := h
  refine ⟨k+1,fun x w le => (h x).trans_lt (Nat.pow_lt_pow_right (by decide) ?_)⟩
  unfold width at le
  rw [Nat.succ_mul] at le
  omega

end RAMLib.Parameters

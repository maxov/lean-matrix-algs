module
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover the denominator using only ordered field operations. Taking the
distance to the nearest integer preserves the reduced denominator. On a
nonzero remainder, inversion at least halves it. -/
@[expose] public section
namespace RAMLib.Algebraic.Denominator

def gap (x : ℚ) := min ((⌈x⌉₊ : ℚ)-x) (1-((⌈x⌉₊ : ℚ)-x))

theorem abs_den (x : ℚ) : |x|.den = x.den := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · simp [abs_of_nonpos h]

theorem gap_den (x : ℚ) : (gap x).den = x.den := by
  have h : ∀ y : ℚ, (1-y).den = y.den := fun y => by simp
  rw [gap,min_def]
  split
  · exact Rat.natCast_sub_den _ _
  · rw [h,Rat.natCast_sub_den]

theorem gap_nonneg {x : ℚ} (hx : 0 ≤ x) : 0 ≤ gap x :=
  le_min (sub_nonneg.mpr (Nat.le_ceil _)) (by linarith [Nat.ceil_lt_add_one hx])

theorem gap_zero {x : ℚ} (h : gap x = 0) : x.den = 1 := by
  rw [← gap_den,h]
  rfl

theorem num_eq (x : ℚ) : |x| * x.den = (x.num.natAbs : ℚ) := by
  have hn : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_ne_zero
  have h : x * x.den = x.num := (eq_div_iff hn).mp x.num_div_den.symm
  rw [← Int.cast_natCast (n := x.num.natAbs),Int.natCast_natAbs,Int.cast_abs,← h,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg x.den : (0 : ℚ) ≤ x.den)]

theorem inverse (x : ℚ) (pos : 0 < gap x) :
    2*((gap x)⁻¹).den ≤ x.den ∧ (gap x)⁻¹ * ((gap x)⁻¹).den = x.den ∧
      ⌈(gap x)⁻¹⌉₊ ≤ x.den := by
  have den := Rat.den_inv_of_ne_zero pos.ne'
  have quot := num_eq (gap x)
  rw [abs_of_pos pos,gap_den,← den] at quot
  have eq : (gap x)⁻¹ * ((gap x)⁻¹).den = x.den := by
    rw [← quot,inv_mul_cancel_left₀ pos.ne']
  have half : 2*gap x ≤ 1 := by
    have left := min_le_left ((⌈x⌉₊ : ℚ)-x) (1-((⌈x⌉₊ : ℚ)-x))
    have right := min_le_right ((⌈x⌉₊ : ℚ)-x) (1-((⌈x⌉₊ : ℚ)-x))
    unfold gap
    linarith
  refine ⟨?_,eq,Nat.ceil_le.mpr ?_⟩
  · have h := mul_le_mul_of_nonneg_right half (Nat.cast_nonneg x.den : (0 : ℚ) ≤ x.den)
    rw [mul_assoc,quot,one_mul] at h
    exact_mod_cast h
  · rw [← eq]
    exact le_mul_of_one_le_right (inv_pos.mpr pos).le
      (by exact_mod_cast ((gap x)⁻¹).den_pos)

end RAMLib.Algebraic.Denominator

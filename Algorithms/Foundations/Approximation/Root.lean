module
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Lower dyadic square roots on the unit interval. Comparisons
use only multiplication, including at the two endpoints. -/
@[expose] public section
noncomputable section
namespace RAMLib.Approximation.Root

def refineAt (x lo h : ℝ) := if x < (lo+h)*(lo+h) then lo else lo+h

def half (i : ℕ) : ℝ := (1/2)^(i+1)

def lower (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => refineAt x (lower x i) (half i)

theorem nonneg (x : ℝ) (i : ℕ) : 0 ≤ lower x i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [lower,refineAt]
    split
    · exact ih
    unfold half
    positivity

theorem bracket {x : ℝ} (pos : 0 ≤ x) (le : x ≤ 1) (i : ℕ) :
    lower x i ≤ Real.sqrt x ∧ Real.sqrt x ≤ lower x i + (1/2)^i := by
  induction i with
  | zero => simpa [lower] using le
  | succ i ih =>
    have h : 0 ≤ lower x i + half i := add_nonneg (nonneg ..) (by unfold half; positivity)
    rw [lower,refineAt]
    split
    next lt =>
      exact ⟨ih.1, Real.sqrt_le_iff.mpr ⟨h,by rw [sq]; exact lt.le⟩⟩
    next ge =>
      refine ⟨(Real.le_sqrt h pos).mpr (by rw [sq]; exact le_of_not_gt ge),ih.2.trans_eq ?_⟩
      unfold half
      rw [pow_succ]
      ring

theorem square_error {x : ℝ} (pos : 0 ≤ x) (le : x ≤ 1) (i : ℕ) :
    |(lower x (i+1))^2 - x| ≤ ((2:ℝ)^i)⁻¹ := by
  let a := lower x (i+1)
  obtain ⟨l,r⟩ := bracket pos le (i+1)
  have top : Real.sqrt x ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using le⟩
  have nn : 0 ≤ a := nonneg ..
  have h : a^2 ≤ x := (pow_le_pow_left₀ nn l 2).trans_eq (Real.sq_sqrt pos)
  rw [abs_of_nonpos (sub_nonpos.mpr h)]
  calc
    _ = (Real.sqrt x - a)*(Real.sqrt x+a) := by
      rw [sub_mul,add_comm (Real.sqrt x) a]; nlinarith [Real.sq_sqrt pos]
    _ ≤ (1/2)^(i+1) * 2 := mul_le_mul (by unfold a; linarith) (by unfold a; linarith)
      (by positivity) (by positivity)
    _ = _ := by rw [pow_succ,one_div,inv_pow]; ring

end RAMLib.Approximation.Root

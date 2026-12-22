module
public import AlgorithmMath.Foundations.Probability.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Rejection by the largest whole multiple of the target range. The
unused suffix pays for another draw, or for missing a short deadline. -/
@[expose] public section
namespace RAMLib.Random.Modulo
open Finset
noncomputable section
variable {d R : ℕ}

def limit (d R : ℕ) := d * (R/d)
def residue (pos : 0 < d) (j : ℕ) : Fin d := ⟨j%d,Nat.mod_lt _ pos⟩

theorem fits : limit d R ≤ R := Nat.mul_div_le _ _
theorem positive (pos : 0 < d) (room : d ≤ R) : 0 < limit d R :=
  Nat.mul_pos pos (Nat.div_pos room pos)

private theorem repeated (pos : 0 < d) (g : Fin d → ℝ) (q : ℕ) :
    ∑ j ∈ range (d*q), g (residue pos j) = ↑(d*q:ℕ) * mean g := by
  induction q with
  | zero => simp
  | succ q ih =>
    have eq (i : Fin d) : residue pos (d*q+i.val) = i :=
      Fin.ext ((Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt i.isLt))
    rw [Nat.mul_succ,sum_range_add,ih,← Fin.sum_univ_eq_sum_range]
    simp only [eq,mean,Fintype.card_fin,Nat.cast_add,add_mul]
    rw [mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)]

theorem law (pos : 0 < d) (g : Fin d → ℝ) (p : ℝ) :
    mean (fun j : Fin R => if j.val < limit d R then g (residue pos j.val) else p) =
      (↑(limit d R) * mean g + ↑(R%d) * p) / R := by
  rw [mean,Fintype.card_fin,Fin.sum_univ_eq_sum_range
    (fun j => if j < limit d R then g (residue pos j) else p)]
  have split : limit d R + R%d = R := by rw [add_comm]; exact Nat.mod_add_div _ _
  congr 1
  conv_lhs => arg 1; rw [← split]
  rw [sum_range_add]
  have lo : ∀ j ∈ range (limit d R), j < limit d R := fun _ => mem_range.mp
  rw [sum_congr rfl (fun j h => ite_eq_left (lo j h))]
  simp [limit,repeated pos]

theorem budget (pos : 0 < d) (room : 2*d ≤ R) (g : Fin d → ℝ)
    {fee penalty : ℝ} (nf : 0 ≤ fee) (np : 0 ≤ penalty)
    (f : Fin R → ℝ)
    (yes : ∀ j, j.val < limit d R → f j ≤ g (residue pos j.val))
    (no : ∀ j, limit d R ≤ j.val → f j ≤ mean g + 2*fee + penalty) :
    mean f ≤ mean g + fee + d/(R:ℝ)*penalty := by
  refine le_trans (b := mean (fun j : Fin R =>
    if j.val < limit d R then g (residue pos j.val) else mean g + 2*fee + penalty))
      (mean_mono (fun j => by split; exact yes j ‹_›; exact no j (by omega))) ?_
  rw [law]
  have rp : (0:ℝ) < R := by exact_mod_cast (by omega : 0 < R)
  have sum : (limit d R:ℝ) + ↑(R%d) = R := by
    exact_mod_cast (add_comm (limit d R) (R%d)).trans (Nat.mod_add_div _ _)
  have le : (↑(R%d):ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt _ pos).le
  have half : (2:ℝ)*d ≤ R := by exact_mod_cast room
  field_simp
  nlinarith only [congrArg (· * mean g) sum,mul_le_mul_of_nonneg_right le np,
    mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ) ≤ 2)).trans half) nf]

end
end RAMLib.Random.Modulo

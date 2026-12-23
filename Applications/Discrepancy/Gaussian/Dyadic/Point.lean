import Applications.Discrepancy.Gaussian.Dyadic.Range

/-! Represent the remaining dyadic interval by its length, so even
the loop counter can be recovered from a field comparison. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
open MatrixDiscrepancy.Scale Translate
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k H : ℕ} {s a t : X} {A : Table n} {x : ℚ}

def gap (H k : ℕ) := point H (2^k)

theorem gap_full (H : ℕ) : gap H (calls H) = (2:ℚ)^H := by
  unfold gap point calls denom
  push_cast
  rw [show 2*H+7 = H+(H+7) by omega,pow_add _ H (H+7),mul_div_cancel_right₀ _ (by positivity)]

theorem gap_end (H : ℕ) : gap H 0 = 1 / (128*(2:ℚ)^H) := by
  unfold gap point denom
  push_cast
  rw [pow_add,mul_comm]
  norm_num

theorem gap_half (H k : ℕ) : gap H (k+1)/2 = gap H k := by
  unfold gap point
  push_cast
  rw [pow_succ]
  ring

theorem gap_step (H j k : ℕ) : point H j + gap H k = point H (j+2^k) := by
  unfold gap point
  rw [Nat.cast_add,add_div]

theorem gap_lt (H k : ℕ) : gap H 0 < gap H (k+1) := by
  unfold gap point denom
  apply div_lt_div_of_pos_right _ (by positivity)
  exact_mod_cast (show (2:ℕ)^0 < 2^(k+1) by gcongr <;> omega)

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic

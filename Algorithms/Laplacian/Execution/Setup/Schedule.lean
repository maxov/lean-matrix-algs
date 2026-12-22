import Algorithms.Laplacian.Execution.Radix
import Algorithms.Laplacian.Elimination.Theory.Parameters

/-! Dyadic inverse failure with three spare bits. All parameters
are obtained by arithmetic, comparison and counting. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open RAMLib RAMLib.Online MatrixAlgorithms
noncomputable section
variable {n m p : ℕ} {δ η ε : ℝ}

def exponent (n : ℕ) (δ : ℝ) := 3 + ⌈δ⌉₊ * Nat.clog 2 n
def confidence (n : ℕ) (δ : ℝ) := 2^exponent n δ
def copies (n : ℕ) (δ η : ℝ) := copiesFor n (confidence n δ) η
def bits (n m : ℕ) (δ η : ℝ) := digits ((m+n)*copies n δ η) (exponent n δ)
def device (kind : Words.Source) (n m : ℕ) (δ η ε : ℝ) :=
  source kind n m (copies n δ η) (precision ε) (exponent n δ)

theorem levels_eq (n : ℕ) (δ : ℝ) :
    levels n (confidence n δ) = 1+Nat.clog 2 n+exponent n δ := by
  rw [levels,confidence,Nat.clog_pow _ _ (by decide)]

theorem acc (n : ℕ) (δ : ℝ) (he : 0 < η) (half : η ≤ 1/2) :
    Accuracy n (copies n δ η) (confidence n δ) η :=
  ⟨he,half,Nat.two_pow_pos _,copiesFor_le _ _ he⟩

theorem pos (n : ℕ) (δ : ℝ) (he : 0 < η) : 0 < copies n δ η := copiesFor_pos _ _ he

theorem large (hn : 1 < n) (δ : ℝ) : 8*(n:ℝ)^δ ≤ confidence n δ := by
  have le : (n:ℝ)^δ ≤ ↑(2^(⌈δ⌉₊*Nat.clog 2 n):ℕ) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) (Nat.le_ceil δ)).trans ?_
    rw [Real.rpow_natCast,mul_comm,pow_mul]
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two n) ⌈δ⌉₊
  rw [confidence,exponent,pow_add,Nat.cast_mul]
  norm_num
  simpa using le

theorem loss_le (hn : 1 < n) (hr : 0 < p) (m : ℕ) (δ : ℝ) :
    1/(confidence n δ:ℝ) + Plan.loss n m p (confidence n δ) (hazard ((m+n)*p) (exponent n δ))
      ≤ 1/(n:ℝ)^δ := by
  have h := small_hazard (n := n) (m := m) hr (exponent n δ)
  change _ ≤ 1/(confidence n δ:ℝ) at h
  have hp : 0 < confidence n δ := Nat.two_pow_pos _
  have le : 5/(confidence n δ:ℝ) ≤ 1/(n:ℝ)^δ := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [large hn δ,show 0 < (n:ℝ)^δ by positivity]
  unfold Plan.loss
  simp only [div_eq_mul_inv] at h le ⊢
  linarith

def prefixTime (n m : ℕ) (δ η ε : ℝ) :=
  120 + 4*(⌈δ⌉₊ + ⌈η⁻¹⌉₊ + precision ε + Nat.clog 2 n +
    Nat.clog 2 ((m+n)*copies n δ η+1) + bits n m δ η)

structure Room (n m w : ℕ) (δ η ε : ℝ) : Prop where
  base : COO.width m+n+n+1+3 < 2^w
  d : ⌈δ⌉₊ < 2^w
  c : ⌈η⁻¹⌉₊ < 2^w
  p : precision ε < 2^w
  radix : 2^bits n m δ η < 2^w
  fixed : 4096 ≤ 2^w

theorem covered (kind : Words.Source) (hn : 1 < n) (m : ℕ) (δ ε : ℝ) (he : 0 < η) :
    Room n m (device kind n m δ η ε).width δ η ε := by
  let r := copies n δ η
  let w := (device kind n m δ η ε).width
  let B := bits n m δ η
  have ok : 2^B < 2^w := (device kind n m δ η ε).fits
  have hi : 4096 ≤ 2^w := (source_spec kind n m (precision ε) (exponent n δ) (pos n δ he)).2.2.2.2
  have M : m+n ≤ (m+n)*r := Nat.le_mul_of_pos_right _ (pos n δ he)
  have fit : 1024*((m+n)*r+1) < 2^w := by
    refine lt_of_le_of_lt ?_ ((radix_lower _ _).trans_lt ok)
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
      (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  have l : 0 < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by simpa)
  have d : ⌈δ⌉₊ ≤ B := by
    have := Nat.le_mul_of_pos_right ⌈δ⌉₊ l
    unfold B bits digits exponent
    omega
  have c : ⌈η⁻¹⌉₊ ≤ r := by
    have := levels_pos n (confidence n δ)
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 256)).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
  have a : r ≤ (m+n)*r := Nat.le_mul_of_pos_left _ (by omega)
  have b : precision ε < 2^w := by
    have wide : Cslib.WordRAM.logWidth 12 (scale n m r (precision ε)) ≤ w :=
      (source_spec kind n m (precision ε) (exponent n δ) (pos n δ he)).1
    have sq := Elimination.square_space (show Cslib.WordRAM.logWidth 8 (scale n m r (precision ε)) ≤ w from
      (Nat.mul_le_mul_right _ (by decide : 8 ≤ 12)).trans wide)
    have lt : precision ε < scale n m r (precision ε) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    change 64*(scale n m r (precision ε)+1)^2 ≤ 2^w at sq
    exact lt.trans_le ((Nat.le_succ _).trans ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans sq)))
  refine ⟨?_,d.trans_lt (Nat.lt_two_pow_self.trans ok),?_,b,ok,hi⟩
  · unfold COO.width COO.height COO.weights COO.columns
    change _ < 2^w
    omega
  change _ < 2^w
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup

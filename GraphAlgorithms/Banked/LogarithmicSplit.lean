import GraphAlgorithms.Banked.StoppedElimination

/-! Choose a square-logarithmic split count. The confidence parameter k
is a positive natural. These definitions also cover n = 0 and k = 1. -/
namespace GraphAlgorithms.Elim
open RealRAM
noncomputable section
open MatrixAlgorithms.SparseFactor MGF
variable {n m r k : ℕ}

def levels (n k : ℕ) := 1 + Nat.clog 2 n + Nat.clog 2 k
def logCopies (n k : ℕ) := 1024 * levels n k ^ 2

theorem levels_pos (n k : ℕ) : 0 < levels n k := by unfold levels; omega
theorem logCopies_pos (n k : ℕ) : 0 < logCopies n k := by
  have := levels_pos n k
  unfold logCopies
  positivity

theorem levels_harmonic (n k : ℕ) : harmonic n ≤ levels n k := by
  refine (harmonic_log n).trans ?_
  unfold levels
  push_cast
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem levels_exp (n k : ℕ) : 2 * (n:ℝ) * k ≤ Real.exp (levels n k) := by
  have h : 2*n*k ≤ 2^levels n k := by
    rw [levels,pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) n))
      (Nat.le_pow_clog (by decide) k)
  refine le_trans (show 2 * (n:ℝ) * k ≤ 2^levels n k by exact_mod_cast h) ?_
  have two : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  simpa [← Real.exp_natCast_mul] using pow_le_pow_left₀ (by norm_num) two (levels n k)

theorem tail_le (n : ℕ) (hk : 0 < k) :
    tailBound n (8 * levels n k) ≤ 1 / (k:ℝ) := by
  rw [tailBound,le_div_iff₀ (by positivity),mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (levels_exp n k) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith only [levels_harmonic n k]

/-- All directions at once with probability at least 1-1/k. -/
theorem log_spectral (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)
    (hr : 0 < r) (hk : 0 < k) (copies : logCopies n k ≤ r) :
    Elim.run (active n) (setup G d pos r hr)
      (fun z => failureIndicator (Accurate (system G d) z)) ≤ 1 / (k:ℝ) := by
  have one : (1:ℝ) ≤ levels n k := by exact_mod_cast levels_pos n k
  have scale : 16 * (8 * (levels n k:ℝ))^2 ≤ r := by
    have h : (logCopies n k:ℝ) ≤ r := by exact_mod_cast copies
    unfold logCopies at h
    push_cast at h
    linarith only [h]
  exact (spectral_tail G d pos hr (by linarith) scale).trans (tail_le n hk)

namespace Incidence

theorem log_builder (B : Bins) (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)
    (hr : 0 < r) (hk : 0 < k) (copies : logCopies n k ≤ r) :
    trial B G d pos hr (fun w => failureIndicator (Built G d pos hr w)) ≤ 1 / (k:ℝ) := by
  refine (failure_mono B G d pos hr (built_of_accurate G d pos hr)).trans ?_
  rw [trial_law B G d pos hr (fun z => failureIndicator (Accurate (system G d) z))]
  exact log_spectral G d pos hr hk copies

end Incidence
end
end GraphAlgorithms.Elim

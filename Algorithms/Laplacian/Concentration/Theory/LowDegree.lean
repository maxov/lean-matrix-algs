import Algorithms.Laplacian.Concentration.Theory.Singular
import Algorithms.Laplacian.Elimination.Theory.LowDegree

/-! Spectral tail for low-degree elimination of a singular Laplacian. -/
namespace GraphAlgorithms.Elim.Low
open Finset MGF
noncomputable section
variable {n m r k : ℕ} {η : ℝ}

def rule (n : ℕ) : Rule n where
  pivots := eligible
  rate := 6
  nn := by norm_num
  subset _ _ := filter_subset _ _
  many V a := by
    have h : (V.card : ℝ) ≤ 2 * (eligible V a).card := by exact_mod_cast half V a
    linarith
  law := run
  empty := run_empty
  step := unfold_run
  cap V a f c h := (run_mono (g := fun _ => c) (fun z _ => h z)).trans_eq (run_const V a c)
  scale := run_scale

theorem spectral (G : Graph n m) (he : 0 < η) (small : η ≤ 1/2)
    (hr : 0 < r) (hk : 0 < k) (copies : 16 * (8 * (levels n k : ℝ) / η)^2 ≤ r) :
    run (active n) (lapStart G r hr) (fun z => failureIndicator (Spectral G η z)) ≤
      1 / (k:ℝ) := by
  have one : (1:ℝ) ≤ levels n k := by exact_mod_cast levels_pos n k
  have hs : 1 ≤ 8 * (levels n k : ℝ) / η := (le_div_iff₀ he).mpr (by linarith)
  refine (rule_spectral_tail G (rule _) he small hr hs copies).trans ?_
  rw [div_mul_cancel₀ _ he.ne',le_div_iff₀ (by positivity),mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (levels_exp n k) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_one_iff]
  change _ + (6 * harmonic n - _) ≤ (0:ℝ)
  linarith only [levels_harmonic n k,one]

def limit (n m r : ℕ) := 4 * ((m+n)*r*(1+Nat.clog 2 n))

theorem draw_bound {G : Graph n m} {hr : 0 < r} {z : Store (n+1)}
    (h : Path (active n) (lapStart G r hr) z) : z.draws ≤ limit n m r := by
  have size : (lapStart G r hr).edges.length ≤ (m+n)*r :=
    split_size (Schur.grounded G 0 (fun _ => le_rfl)) r hr
  have nn : 0 ≤ harmonic n := harmonic_mono (Nat.zero_le _)
  have le := h.draws
  rw [active_card,show (lapStart G r hr).draws = 0 from rfl,Nat.cast_zero,zero_add] at le
  apply Nat.cast_le (α := ℝ) |>.mp
  unfold limit
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,← mul_assoc]
  exact le.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr size)
    (by norm_num)) (harmonic_log n) nn (by positivity))

end
end GraphAlgorithms.Elim.Low

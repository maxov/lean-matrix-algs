import Applications.Cut.Nonuniform.Embedding.Theory.Bounds
import Applications.Cut.Nonuniform.Embedding.Theory.Moments

/-!
# Lower bounds after clipping

A sign projection retains a fixed fraction of every individual coordinate
after clipping. For a general random variable a first moment lower bound
and a second moment upper bound also give a clipped first moment estimate.
-/

noncomputable section
open Finset
namespace SC

private theorem clip_pair (x a h : ℝ) (hh : 0 ≤ h) :
    (1/2 : ℝ) * min |a| h ≤ (min |x+a| h + min |x-a| h) / 2 := by
  have hab := abs_sub (x+a) (x-a)
  rw [show x+a-(x-a) = 2*a by ring, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hab
  rcases le_total |x+a| |x-a| with hle | hle
  · have hmin := min_le_min_right h (show |a| ≤ |x-a| by linarith)
    linarith only [hmin, le_min (abs_nonneg (x+a)) hh]
  · have hmin := min_le_min_right h (show |a| ≤ |x+a| by linarith)
    linarith only [hmin, le_min (abs_nonneg (x-a)) hh]

/-- For each paired set of signs at least one projection has absolute
value at least the magnitude of the chosen coefficient. -/
theorem clip_proj_half {I : Type} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (i : I) (h : ℝ) (hh : 0 ≤ h) :
    (1/2 : ℝ) * min |v i| h ≤ av (fun ε => min |proj v ε| h) := by
  unfold proj
  rw [← insert_erase (mem_univ i), av_insert v (notMem_erase i univ) (fun t => min |t| h)]
  rw [← av_const (α := I → Bool) ((1/2 : ℝ) * min |v i| h)]
  exact av_mono fun ε => clip_pair _ (v i) h hh

theorem clip_proj {I : Type} [Fintype I] [DecidableEq I]
    (v : I → ℝ) (i : I) (h : ℝ) (hh : 0 ≤ h) :
    (1/64 : ℝ) * min |v i| h ≤ av (fun ε => min |proj v ε| h) :=
  le_trans (mul_le_mul_of_nonneg_right (by norm_num) (le_min (abs_nonneg _) hh))
    (clip_proj_half v i h hh)

private theorem clip_quad (t h : ℝ) (hh : 0 < h) :
    8192*h * |t| ≤ t^2 + 16777216*h * min |t| h := by
  rcases le_total |t| h with hle | hle
  · rw [min_eq_left hle]
    linarith only [sq_nonneg t, mul_nonneg hh.le (abs_nonneg t)]
  · rw [min_eq_right hle, ← sq_abs t]
    linarith only [sq_nonneg (|t| - 4096*h)]

/-- Completing the square bounds the loss due to clipping. -/
theorem clip_lower_strong {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    (h : ℝ) (hh : 0 < h) (hlo : h/4096 ≤ av (fun w => |f w|))
    (hhi : av (fun w => (f w)^2) ≤ h^2) :
    h / 16777216 ≤ av (fun w => min |f w| h) := by
  have hm := av_mono (fun w => clip_quad (f w) h hh)
  rw [av_mul, av_add, av_mul] at hm
  apply (mul_le_mul_iff_right₀ hh).mp
  linarith only [hm, hhi, mul_le_mul_of_nonneg_left hlo hh.le]

theorem clip_lower {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    (h : ℝ) (hh : 0 < h) (hlo : h/4096 ≤ av (fun w => |f w|))
    (hhi : av (fun w => (f w)^2) ≤ h^2) :
    h / 67108864 ≤ av (fun w => min |f w| h) :=
  le_trans (by linarith only [hh]) (clip_lower_strong f h hh hlo hhi)

end SC

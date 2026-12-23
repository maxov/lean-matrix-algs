import Applications.Cut.Nonuniform.Rounding.Theory.Sampler
import Applications.Cut.Nonuniform.Embedding.Theory.Clip

/-! Clipping after the second projection. No small-ball estimate is assumed. -/
noncomputable section
namespace SC
open Finset

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
    {d : V → V → ℝ} {v : V → I → ℝ} {P : Plan V}

theorem witness_inc (hv : ∀ x y, energy (v x - v y) = d x y)
    (pg : Good d v P) (x y : V) (hp : 0 < d x y) :
    ∃ r ∈ P.radii, d x y / 4096 ≤ av (fun ε => |increment d v P x y ε r|) ∧
      av (fun ε => (increment d v P x y ε r)^2) ≤ d x y ^2 := by
  let H r := score d v r (P.grids r)
  obtain ⟨r, hr, hsmall, hlo⟩ := scale_witness hv P.radii pg.cover H pg.localBounds x y hp
  have he := pg.pos r hr
  have hw := (pg.wt r hr).1
  refine ⟨r, hr, ?_, ?_⟩
  · have hw0 : 0 ≤ (P.weight r : ℝ) := le_trans (by positivity) hw
    simp only [increment, abs_mul, abs_of_nonneg hw0, av_mul]
    have hb := mul_le_mul_of_nonneg_right hw
      (av_nonneg (f := fun ε => |H r x ε - H r y ε|) (fun _ => abs_nonneg _))
    change d x y / 4096 ≤ (P.weight r : ℝ) * av (fun ε => |H r x ε - H r y ε|)
    linarith only [hb, hlo]
  · have hf := fine_bound hv (pg.localBounds r hr) x y (by linarith)
    refine (inc_sq pg x y r hr).trans ((mul_le_mul_of_nonneg_left hf he.le).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hsmall hp.le, sq_nonneg (d x y)]

/-- A universal numerical lower bound for the clipped first moment. -/
def retention : ℝ := 1 / 33554432
theorem retention_pos : 0 < retention := by norm_num [retention]

theorem sample_lower (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (pg : Good d v P) (x y : V) :
    retention * d x y ≤
    av (fun w => min |sampler d v P w x - sampler d v P w y| (d x y)) := by
  rcases (hd.nonneg x y).eq_or_lt with h|h
  · rw [← h, mul_zero]
    exact av_nonneg fun w => le_min (abs_nonneg _) le_rfl
  obtain ⟨r, hr, hlo, hhi⟩ := witness_inc hv pg x y h
  let F (ε : I → Bool) (t : ↥P.radii) := increment d v P x y ε t
  let i : ↥P.radii := ⟨r,hr⟩
  have hl := clip_lower_strong (fun ε => F ε i) (d x y) h hlo hhi
  rw [av_prod]
  simp only [sample_diff]
  refine le_trans ?_ (av_mono (fun ε => clip_proj_half (F ε) i (d x y) h.le))
  rw [av_mul]
  unfold retention
  linarith only [hl]

end SC

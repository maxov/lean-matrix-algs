import Applications.Cut.Nonuniform.Embedding.Theory.Separation
import Applications.Cut.Nonuniform.Relaxation.Theory.Gram

/-! A finite Euclidean embedding. Keep all sign outcomes, then factor the
Gram matrix to get at most one coordinate per point. -/
noncomputable section
namespace SC
open Finset
variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I]
    {d : V → V → ℝ} {v : V → I → ℝ}

theorem euclidean_embedding (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (hn : 2 ≤ Fintype.card V) :
    ∃ (n : ℕ) (f : V → Fin n → ℝ), n ≤ Fintype.card V ∧ ∀ x y,
      retention * d x y ≤ Real.sqrt (energy (f x - f y)) ∧
      Real.sqrt (energy (f x - f y)) ≤ amp V * d x y := by
  classical
  obtain ⟨P, pg⟩ := plan_exists hd hv hn
  let Ω := Coins I P.radii
  let F := sampler d v P
  let g (x : V) (i : Ω) := F i x / Real.sqrt (Fintype.card Ω)
  obtain ⟨Q, hs, hp, hq⟩ := vectors_psd g
  obtain ⟨n, f, hsize, hf⟩ := real_distances Q hs hp
  refine ⟨n, f, hsize, fun x y => ?_⟩
  rw [hf, ← hq]
  have he : energy (g x - g y) = av (fun w => (F w x - F w y)^2) := by
    simp only [energy, av, RAMLib.Random.mean, g, Pi.sub_apply, ← sub_div, div_pow, ← sum_div,
      Real.sq_sqrt (Nat.cast_nonneg (Fintype.card Ω))]
    rfl
  rw [he]
  have hlo := sample_lower hd hv pg x y
  have hhi := sample_upper hd hv pg hn x y
  constructor
  · calc
      _ ≤ av (fun w => |F w x - F w y|) := hlo.trans (av_mono fun _ => min_le_left _ _)
      _ ≤ _ := Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using av_sq_le (fun w => |F w x - F w y|))
  · apply (Real.sqrt_le_left (mul_nonneg (amp_pos hn).le (hd.nonneg x y))).mpr
    rw [mul_pow]
    exact hhi

end SC

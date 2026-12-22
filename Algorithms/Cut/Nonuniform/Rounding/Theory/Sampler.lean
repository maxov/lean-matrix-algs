import Algorithms.Cut.Nonuniform.Embedding.Theory.Smoother
import Algorithms.Cut.Nonuniform.Embedding.Theory.Scales
import Algorithms.Cut.Nonuniform.Embedding.Theory.Bounds

/-! One common sign projection across all scales, plus independent
signs on scales. Rational weights within a factor two suffice. -/
noncomputable section
namespace SC
open Finset
variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

theorem av_prod {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    av f = av (fun a => av (fun b => f (a,b))) := by
  simp only [av, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    ← sum_div, div_div, mul_comm (Fintype.card B : ℝ)]

abbrev Coins (I : Type) (R : Finset ℝ) := (I → Bool) × (↥R → Bool)

/-- Chosen before sampling, independently of capacities and demands. -/
structure Plan (V : Type) [Fintype V] [DecidableEq V] where
  radii : Finset ℝ
  grids : ℝ → Grid V
  weight : ℝ → ℚ
  size : radii.card ≤ Fintype.card V * Fintype.card V

def sampler (d : V → V → ℝ) (v : V → I → ℝ) (P : Plan V)
    (w : Coins I P.radii) (x : V) : ℝ :=
  proj (fun r : ↥P.radii => (P.weight r : ℝ) * score d v r (P.grids r) x w.1) w.2

def amp (V : Type) [Fintype V] : ℝ := 36 * Real.sqrt (Real.log (Fintype.card V : ℝ))

omit [DecidableEq V] in
theorem amp_pos (hn : 2 ≤ Fintype.card V) : 0 < amp V := by
  have h : 1 < (Fintype.card V : ℝ) := by exact_mod_cast (show 1 < Fintype.card V from hn)
  exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (Real.log_pos h))

structure Good (d : V → V → ℝ) (v : V → I → ℝ) (P : Plan V) : Prop where
  pos : ∀ r ∈ P.radii, 0 < r
  wt : ∀ r ∈ P.radii, Real.sqrt r / 2 ≤ (P.weight r : ℝ) ∧ (P.weight r : ℝ) ≤ Real.sqrt r
  cover : ∀ x y, 0 < d x y → ∃ r ∈ P.radii, d x y / 32768 < r ∧ r ≤ d x y / 4096
  fine : ∀ h : ℝ, 0 ≤ h → ∑ r ∈ P.radii.filter (fun r => r < h), r ≤ 2*h
  logs : ∀ x, ∑ r ∈ P.radii, growth d x r ≤ Real.log (Fintype.card V : ℝ)
  localBounds : ∀ r ∈ P.radii, AtScale d v r (score d v r (P.grids r))

variable {d : V → V → ℝ} {v : V → I → ℝ} {P : Plan V}

theorem plan_exists (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (hn : 2 ≤ Fintype.card V) : ∃ P : Plan V, Good d v P := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨R, hp, hcov, hf, hl, hsize⟩ := scales hd
  have grid (r : ℝ) : ∃ g : Grid V, r ∈ R → AtScale d v r (score d v r g) := by
    by_cases h : r ∈ R
    · obtain ⟨g, hg⟩ := smooth_scale hd hv (hp r h)
      exact ⟨g, fun _ => hg⟩
    · obtain ⟨g, -⟩ := smooth_scale hd hv (r := 1) (by norm_num)
      exact ⟨g, fun h' => (h h').elim⟩
  have weight (r : ℝ) : ∃ q : ℚ, r ∈ R → Real.sqrt r / 2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ Real.sqrt r := by
    by_cases h : r ∈ R
    · have hh := Real.sqrt_pos.mpr (hp r h)
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show Real.sqrt r / 2 < Real.sqrt r by linarith)
      exact ⟨q, fun _ => ⟨hq.le, hq'.le⟩⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose g hg using grid
  choose q hq using weight
  exact ⟨⟨R, g, q, hsize⟩, hp, hq, hcov, hf, hl, hg⟩

def increment (d : V → V → ℝ) (v : V → I → ℝ) (P : Plan V)
    (x y : V) (ε : I → Bool) (r : ℝ) :=
  (P.weight r : ℝ) * (score d v r (P.grids r) x ε - score d v r (P.grids r) y ε)

omit [DecidableEq I] in
theorem sample_diff (P : Plan V) (x y : V) (ε : I → Bool) (σ : ↥P.radii → Bool) :
    sampler d v P (ε, σ) x - sampler d v P (ε, σ) y =
    proj (fun r : ↥P.radii => increment d v P x y ε r) σ := by
  unfold sampler
  rw [← proj_sub]
  simp only [increment, ← mul_sub, Pi.sub_def]

theorem inc_sq (pg : Good d v P) (x y : V) (r : ℝ) (hr : r ∈ P.radii) :
    av (fun ε => (increment d v P x y ε r)^2) ≤
      r * av (fun ε => (score d v r (P.grids r) x ε - score d v r (P.grids r) y ε)^2) := by
  have hw := pg.wt r hr
  have h0 : 0 ≤ (P.weight r : ℝ) := le_trans (by positivity) hw.1
  have h := (sq_le_sq₀ h0 (Real.sqrt_nonneg r)).mpr hw.2
  rw [Real.sq_sqrt (pg.pos r hr).le] at h
  simp only [increment, mul_pow, av_mul]
  exact mul_le_mul_of_nonneg_right h (av_nonneg fun _ => sq_nonneg _)

theorem sample_upper (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (pg : Good d v P) (hn : 2 ≤ Fintype.card V) (x y : V) :
    av (fun w => (sampler d v P w x - sampler d v P w y)^2) ≤ (amp V)^2 * d x y ^ 2 := by
  rw [av_prod]
  simp only [sample_diff, proj_sq, energy]
  have he (ε : I → Bool) := sum_coe_sort P.radii (fun r => (increment d v P x y ε r)^2)
  simp_rw [he]
  rw [av_sum]
  exact (sum_le_sum (inc_sq pg x y)).trans (scales_upper hd hv P.radii pg.pos pg.fine
    pg.logs (fun r => score d v r (P.grids r)) pg.localBounds hn x y)
end SC

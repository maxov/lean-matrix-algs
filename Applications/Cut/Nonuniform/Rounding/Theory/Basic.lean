import Applications.Cut.Nonuniform.Embedding.Theory.Separation
import Applications.Cut.Nonuniform.Rounding.Theory.Success

/-!
# Nonuniform sparsest cut

The seed is a pair of Boolean vectors. For an arbitrary feasible input the set
of seeds admitting a good sweep cut has uniform probability at least 2⁻²⁶.
There are no promises about the distribution of the demands.
-/
noncomputable section
open Finset
namespace SC

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def loss (V : Type) [Fintype V] := 2 * amp V / retention

omit [DecidableEq V] in
theorem loss_formula (V : Type) [Fintype V] :
    loss V = 2415919104 * Real.sqrt (Real.log (Fintype.card V : ℝ)) := by
  unfold loss amp retention
  ring

def wins (C D d : V → V → ℝ) (S : Finset V) : Prop :=
  0 < cost D (cut S) ∧
  cost C (cut S) * cost D d ≤ loss V * cost C d * cost D (cut S)

def sweepWins (C D d : V → V → ℝ) (f : V → ℝ) : Prop :=
  ∃ t : ℝ, wins C D d (univ.filter (fun x => t < f x))

/-- The largest score at or below a winning threshold gives the same cut.
Positive demand rules out the all-vertices cut, so this score exists. -/
theorem sweepWins_iff_observed {C D d : V → V → ℝ} {f : V → ℝ} :
    sweepWins C D d f ↔ ∃ u, wins C D d (univ.filter fun x => f u < f x) := by
  refine ⟨?_, fun ⟨u, h⟩ => ⟨f u, h⟩⟩
  rintro ⟨t, h⟩
  have low : ∃ x, f x ≤ t := by
    by_contra! hall
    have hp := h.1
    simp [hall, cost, cut] at hp
  obtain ⟨u, hu, hmax⟩ := exists_max_image (univ.filter fun x => f x ≤ t) f
    (by simpa [filter_nonempty_iff] using low)
  refine ⟨u, ?_⟩
  have eq : (univ.filter fun x => f u < f x) = univ.filter fun x => t < f x := by
    refine filter_congr fun x hx => ⟨?_, fun ht => (mem_filter.mp hu).2.trans_lt ht⟩
    exact fun hlt => lt_of_not_ge fun le => hlt.not_ge (hmax x (mem_filter.mpr ⟨hx, le⟩))
  rwa [eq]

def prob {Ω : Type} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact av fun w => if E w then (1 : ℝ) else 0

private theorem indicator_mono {p q : Prop} [Decidable p] [Decidable q] (h : p → q) :
    (if p then (1 : ℝ) else 0) ≤ if q then 1 else 0 := by
  by_cases hp : p
  · simp [hp, h hp]
  · rw [ite_eq_right hp]
    exact ite_nonneg zero_le_one le_rfl

theorem prob_mono {Ω : Type} [Fintype Ω] {A B : Ω → Prop}
    (h : ∀ w, A w → B w) : prob A ≤ prob B := by
  classical
  exact av_mono fun w => indicator_mono (h w)

theorem prob_comp_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (E : B → Prop) :
    prob (fun a => E (e a)) = prob E :=
  av_equiv e _ _ (fun _ => rfl)

theorem prob_witness {Ω : Type} [Fintype Ω] (E : Ω → Prop)
    (h : 0 < prob E) : ∃ w, E w := by
  by_contra! ha
  simp [prob, ha, av, RAMLib.Random.mean] at h

theorem coin_count (I : Type) [Fintype I] [DecidableEq I] (P : Plan V) :
    Fintype.card (Coins I P.radii) = 2^(Fintype.card I + P.radii.card) := by
  simp [Coins, pow_add]

theorem sweep_point {C D d : V → V → ℝ} (hc : ∀ x y, 0 ≤ C x y)
    (hw : ∀ x y, 0 ≤ D x y) (hp : 0 < cost D d) (f : V → ℝ)
    (h : 0 < cost D (fun x y => |f x - f y|) ∧
      cost C (fun x y => |f x - f y|) * cost D d ≤
        loss V * cost C d * cost D (fun x y => |f x - f y|)) :
    sweepWins C D d f := by
  have hk := (le_div_iff₀ hp).mpr h.2
  rw [← div_mul_eq_mul_div] at hk
  obtain ⟨t, h₁, h₂⟩ := threshold C D hc hw f _ h.1 hk
  rw [div_mul_eq_mul_div, le_div_iff₀ hp] at h₂
  exact ⟨t, h₁, h₂⟩

variable {d C D : V → V → ℝ} {v : V → I → ℝ} {P : Plan V}

theorem plan_success (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (pg : Good d v P) (hn : 2 ≤ Fintype.card V) (hc : ∀ x y, 0 ≤ C x y)
    (hw : ∀ x y, 0 ≤ D x y) (hp : 0 < cost D d) :
    1/67108864 ≤ prob (fun w => sweepWins C D d (sampler d v P w)) := by
  classical
  have h := truncated_success C D d (sampler d v P) retention (amp V)
    retention_pos (amp_pos hn) hc hw hd.nonneg hp
    (sample_lower hd hv pg) (sample_upper hd hv pg hn)
  rw [show 1/(67108864:ℝ) = retention/2 by norm_num [retention]]
  refine h.trans (av_mono fun w => ?_)
  exact indicator_mono (sweep_point hc hw hp (sampler d v P w))

/-- One fixed sampler works for arbitrary nonnegative capacities and demands.
The success event explicitly demands a positive-denominator threshold cut. -/
theorem randomized_rounding (hd : Valid d) (hv : ∀ x y, energy (v x - v y) = d x y)
    (hn : 2 ≤ Fintype.card V) :
    ∃ P : Plan V, Good d v P ∧
      Fintype.card (Coins I P.radii) ≤ 2^(Fintype.card I + Fintype.card V * Fintype.card V) ∧
      ∀ (C D : V → V → ℝ), (∀ x y, 0 ≤ C x y) → (∀ x y, 0 ≤ D x y) → 0 < cost D d →
        1/67108864 ≤ prob (fun w => sweepWins C D d (sampler d v P w)) := by
  obtain ⟨p, hg⟩ := plan_exists hd hv hn
  refine ⟨p, hg, ?_, fun _ _ hc hw hp => plan_success hd hv hg hn hc hw hp⟩
  rw [coin_count]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left p.size _)

/-- A cut whose ratio is at most the universal loss times that of the input.
The statement uses cross multiplication and covers zero capacity. -/
theorem nonuniform_sparsest_cut (hd : Valid d)
    (hv : ∀ x y, energy (v x - v y) = d x y) (hn : 2 ≤ Fintype.card V)
    (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y) (hp : 0 < cost D d) :
    ∃ S : Finset V, 0 < cost D (cut S) ∧
      cost C (cut S) * cost D d ≤
        2415919104 * Real.sqrt (Real.log (Fintype.card V : ℝ)) * cost C d * cost D (cut S) := by
  obtain ⟨p, -, -, h⟩ := randomized_rounding hd hv hn
  obtain ⟨w, t, hs, hk⟩ := prob_witness _ (lt_of_lt_of_le (by norm_num) (h C D hc hw hp))
  rw [loss_formula] at hk
  exact ⟨_, hs, hk⟩

end SC

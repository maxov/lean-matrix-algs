import Applications.Cut.Nonuniform.Reduction.Theory.RationalScore
import Applications.Cut.Nonuniform.Reduction.Theory.RationalSweep
import Applications.Cut.Nonuniform.Elimination.Theory.Eliminate

/-! Executable final step, given the finite rational data. This file proves
the existence of the data for symmetric rational positive semidefinite inputs.
It makes no Turing runtime assertion about constructing the data. -/
namespace SC

variable {V : Type} [Fintype V] [DecidableEq V]

def runTrial {k m : ℕ} (C D : V → V → ℚ) (v : V → Fin k → ℚ)
    (T : Fin m → RationalScale V) (w : (Fin k → Bool) × (Fin m → Bool)) : Finset V :=
  rationalSweep C D (rationalSampler v T w.1 w.2)

noncomputable def realWeights (M : V → V → ℚ) (x y : V) := (M x y : ℝ)

omit [Fintype V] [DecidableEq V] in
theorem realWeights_nonneg {W : V → V → ℚ} (hw : ∀ x y, 0 ≤ W x y) :
    ∀ x y, 0 ≤ realWeights W x y := fun x y => Rat.cast_nonneg.mpr (hw x y)

theorem rational_trial {k : ℕ} (v : V → Fin k → ℚ) (P : Plan V) (d : V → V → ℝ)
    (C D : V → V → ℚ) (hp : 0 < cost (realWeights D) d) :
    prob (fun w => sweepWins (realWeights C) (realWeights D) d
      (sampler d (fun x i => (v x i : ℝ)) P w)) ≤
    prob (fun w => wins (realWeights C) (realWeights D) d (runTrial C D v (P.table d) w)) := by
  classical
  let J (f : V → ℝ) : ℝ := if sweepWins (realWeights C) (realWeights D) d f then 1 else 0
  change av (fun w => J (sampler d (fun x i => (v x i : ℝ)) P w)) ≤ _
  rw [← rationalSampler_av d v P J]
  exact prob_mono fun _ => rationalSweep_wins C D _ d hp

noncomputable def gramDist (Q : V → V → ℚ) (x y : V) :=
  ((Q x x + Q y y - 2 * Q x y : ℚ) : ℝ)

/-- For every rational SDP Gram matrix the same rational tables and vectors
work for all capacities and demands. The sampled output is the exact result
of the executable function runTrial, including on ties and failed sweeps. -/
theorem rational_rounding (Q : V → V → ℚ)
    (hs : ∀ x y, Q x y = Q y x)
    (hQ : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y)
    (hd : Valid (gramDist Q)) (hn : 2 ≤ Fintype.card V) :
    ∃ (k m : ℕ) (v : V → Fin k → ℚ) (T : Fin m → RationalScale V),
      (∀ x y, energy ((fun i => (v x i : ℝ)) - (fun i => (v y i : ℝ))) = gramDist Q x y) ∧
      m ≤ Fintype.card V * Fintype.card V ∧
      (∀ j x, ((T j).rows x).length ≤ Fintype.card V) ∧
      ∀ (C D : V → V → ℚ), (∀ x y, 0 ≤ C x y) → (∀ x y, 0 ≤ D x y) →
        0 < cost (realWeights D) (gramDist Q) →
        1/67108864 ≤ prob (fun w => wins (realWeights C) (realWeights D)
          (gramDist Q) (runTrial C D v T w)) := by
  obtain ⟨k, v, hv⟩ := rational_distances Q hs hQ
  let a (x : V) (i : Fin k) := (v x i : ℝ)
  obtain ⟨P, pg⟩ := plan_exists (v := a) hd hv hn
  refine ⟨k, P.radii.card, v, P.table (gramDist Q), hv, P.size,
    (P.table_size (gramDist Q)).2, ?_⟩
  intro C D hc hw hp
  apply le_trans _ (rational_trial v P _ C D hp)
  exact plan_success (v := a) hd hv pg hn (realWeights_nonneg hc) (realWeights_nonneg hw) hp

end SC

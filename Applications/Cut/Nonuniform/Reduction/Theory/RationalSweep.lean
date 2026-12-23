import Applications.Cut.Nonuniform.Rounding.Theory.Basic

/-!
A finite sweep with exact rational arithmetic. Each distinct score gives
at most one candidate. Only cuts with positive demand enter the minimum.
Lexicographic order resolves ties in favor of the lower threshold.
-/

open Finset
namespace SC

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Crossing weight of an ordered-pair matrix. -/
def rationalCutCost (W : V → V → ℚ) (S : Finset V) : ℚ :=
  ∑ x, ∑ y, if x ∈ S ↔ y ∈ S then 0 else W x y

def rationalAbove (f : V → ℚ) (q : ℚ) : Finset V :=
  univ.filter fun x => q < f x

/-- Enumerate the distinct scores, discarding zero or negative demand. -/
def rationalThresholds (D : V → V → ℚ) (f : V → ℚ) : Finset ℚ :=
  (univ.image f).filter fun q => 0 < rationalCutCost D (rationalAbove f q)

/-- The first coordinate is the sparsity and the second is the threshold. -/
def rationalCandidates (C D : V → V → ℚ) (f : V → ℚ) : Finset (ℚ ×ₗ ℚ) :=
  (rationalThresholds D f).image fun q =>
    let S := rationalAbove f q
    toLex (rationalCutCost C S / rationalCutCost D S, q)

/-- Return a best positive-demand sweep cut, or the empty set if none exists. -/
def rationalSweep (C D : V → V → ℚ) (f : V → ℚ) : Finset V :=
  let A := rationalCandidates C D f
  if h : A.Nonempty then rationalAbove f (ofLex (A.min' h)).2 else ∅

theorem rationalSweep_size (C D : V → V → ℚ) (f : V → ℚ) :
    (rationalCandidates C D f).card ≤ (rationalThresholds D f).card ∧
    (rationalThresholds D f).card ≤ (univ.image f).card ∧
    (univ.image f).card ≤ Fintype.card V :=
  ⟨card_image_le, card_filter_le _ _, card_image_le⟩

theorem rationalCutCost_cast (W : V → V → ℚ) (S : Finset V) :
    (rationalCutCost W S : ℝ) = cost (fun x y => (W x y : ℝ)) (cut S) := by
  simp only [rationalCutCost, cost, Rat.cast_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : x ∈ S ↔ y ∈ S <;> simp [cut, h]

/-- The computed cut has positive demand and does at least as well as
any positive-demand cut at an observed score. -/
theorem rationalSweep_min (C D : V → V → ℚ) (f : V → ℚ) (q : ℚ)
    (hq : q ∈ univ.image f) (hp : 0 < rationalCutCost D (rationalAbove f q)) :
    0 < rationalCutCost D (rationalSweep C D f) ∧
    rationalCutCost C (rationalSweep C D f) / rationalCutCost D (rationalSweep C D f) ≤
      rationalCutCost C (rationalAbove f q) / rationalCutCost D (rationalAbove f q) := by
  let A := rationalCandidates C D f
  have hq' : toLex (rationalCutCost C (rationalAbove f q) /
      rationalCutCost D (rationalAbove f q), q) ∈ A :=
    mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hp⟩, rfl⟩
  have hA : A.Nonempty := ⟨_, hq'⟩
  have hle := Prod.Lex.monotone_fst _ _ (A.min'_le _ hq')
  obtain ⟨s, hs, he⟩ := mem_image.mp (A.min'_mem hA)
  rw [← he] at hle
  rw [rationalSweep, dite_eq_left hA, ← he]
  exact ⟨(mem_filter.mp hs).2, hle⟩

/-- Every successful real sweep of the cast rational score yields a
successful cut from the executable rational sweep. -/
theorem rationalSweep_wins (C D : V → V → ℚ) (f : V → ℚ) (d : V → V → ℝ)
    (hp : 0 < cost (fun x y => (D x y : ℝ)) d)
    (hs : sweepWins (fun x y => (C x y : ℝ)) (fun x y => (D x y : ℝ)) d
      (fun x => (f x : ℝ))) :
    wins (fun x y => (C x y : ℝ)) (fun x y => (D x y : ℝ)) d (rationalSweep C D f) := by
  obtain ⟨u, ht, hwin⟩ := sweepWins_iff_observed.mp hs
  simp only [Rat.cast_lt] at ht hwin
  have hq : 0 < rationalCutCost D (rationalAbove f (f u)) := by
    rw [← Rat.cast_pos (K := ℝ), rationalCutCost_cast]
    exact ht
  obtain ⟨hpos, hle⟩ := rationalSweep_min C D f (f u) (mem_image_of_mem f (mem_univ _)) hq
  rw [← Rat.cast_pos (K := ℝ), rationalCutCost_cast] at hpos
  rw [← Rat.cast_le (K := ℝ)] at hle
  simp only [Rat.cast_div, rationalCutCost_cast] at hle
  exact ⟨hpos, (div_le_div_iff₀ hpos hp).mp (hle.trans ((div_le_div_iff₀ ht hp).mpr hwin))⟩

end SC

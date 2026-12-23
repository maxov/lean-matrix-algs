import Applications.Cut.Nonuniform.Relaxation.Theory.Approximate

/-!
Find a zero-capacity cut by growing one component from each vertex.
Positive capacity in either direction joins the two endpoints. A search
needs at most as many rounds as there are vertices.
-/

open Finset
namespace SC

variable {V : Type} [Fintype V] [LinearOrder V]

def expand (C : V → V → ℚ) (S : Finset V) : Finset V :=
  S ∪ univ.filter fun y => ∃ x ∈ S, 0 < C x y ∨ 0 < C y x

def explore (C : V → V → ℚ) (x : V) : ℕ → Finset V
  | 0 => {x}
  | n + 1 => expand C (explore C x n)

/-- The component containing the seed, ignoring the orientation of edges. -/
def capacityComponent (C : V → V → ℚ) (x : V) : Finset V :=
  explore C x (Fintype.card V)

def freeSeeds (C D : V → V → ℚ) : Finset V :=
  univ.filter fun x => 0 < rationalCutCost D (capacityComponent C x) ∧
    rationalCutCost C (capacityComponent C x) = 0

/-- Return the first component carrying positive crossing demand at zero cost. -/
def freeCut (C D : V → V → ℚ) : Option (Finset V) :=
  let A := freeSeeds C D
  if h : A.Nonempty then some (capacityComponent C (A.min' h)) else none

variable {C D : V → V → ℚ} {S : Finset V}

theorem freeCut_some (h : freeCut C D = some S) :
    0 < rationalCutCost D S ∧ rationalCutCost C S = 0 := by
  by_cases ha : (freeSeeds C D).Nonempty
  · rw [freeCut, dite_eq_left ha, Option.some.injEq] at h
    rw [← h]
    exact (mem_filter.mp ((freeSeeds C D).min'_mem ha)).2
  · simp [freeCut, ha] at h

theorem capacityComponent_stable (C : V → V → ℚ) (x : V) :
    capacityComponent C x = expand C (capacityComponent C x) := by
  have aux (n : ℕ) : explore C x n = expand C (explore C x n) ∨
      n < (explore C x n).card := by
    induction n with
    | zero => right; simp [explore]
    | succ n ih =>
      rw [explore]
      by_cases h : explore C x n = expand C (explore C x n)
      · exact Or.inl (congrArg (expand C) h)
      · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          (show explore C x n ⊆ expand C (explore C x n) ∧ _ from ⟨subset_union_left, h⟩))
        exact Or.inr (lt_of_le_of_lt (ih.resolve_left h) hlt)
  exact (aux _).resolve_right (not_lt.mpr (card_le_univ _))

private theorem zero_iff (hc : ∀ x y, 0 ≤ C x y) (T : Finset V) :
    rationalCutCost C T = 0 ↔ ∀ x y, 0 < C x y → (x ∈ T ↔ y ∈ T) := by
  have hn (x y : V) : 0 ≤ (if x ∈ T ↔ y ∈ T then 0 else C x y) := by
    split
    · exact le_rfl
    · exact hc x y
  rw [rationalCutCost, sum_eq_zero_iff_of_nonneg (fun x _ => sum_nonneg fun y _ => hn x y)]
  constructor
  · intro h x y hp
    have he := (sum_eq_zero_iff_of_nonneg (fun j _ => hn x j)).mp
      (h x (mem_univ _)) y (mem_univ _)
    by_contra hh
    rw [ite_eq_right hh] at he
    exact hp.ne' he
  · intro h x _
    refine sum_eq_zero fun y _ => ?_
    split
    · rfl
    · exact le_antisymm (le_of_not_gt fun hp => ‹¬ _› (h x y hp)) (hc x y)

private theorem component_zero (hc : ∀ x y, 0 ≤ C x y) (x : V) :
    rationalCutCost C (capacityComponent C x) = 0 := by
  refine (zero_iff hc _).mpr fun u v huv => ?_
  constructor
  · intro hu
    rw [capacityComponent_stable C x]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, u, hu, Or.inl huv⟩)
  · intro hv
    rw [capacityComponent_stable C x]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, v, hv, Or.inr huv⟩)

private theorem component_side (hc : ∀ x y, 0 ≤ C x y) (hS : rationalCutCost C S = 0)
    (x : V) : x ∈ capacityComponent C x ∧
      ∀ y ∈ capacityComponent C x, (x ∈ S ↔ y ∈ S) := by
  have h := (zero_iff hc _).mp hS
  unfold capacityComponent
  induction Fintype.card V with
  | zero => simp [explore]
  | succ n ih =>
    rw [explore]
    refine ⟨mem_union_left _ ih.1, fun y hy => ?_⟩
    rcases mem_union.mp hy with h0 | h1
    · exact ih.2 y h0
    obtain ⟨z, hz, hzy⟩ := (mem_filter.mp h1).2
    exact (ih.2 z hz).trans (hzy.elim (h z y) (fun hp => (h y z hp).symm))

/-- Failure certifies the absence of any zero-capacity cut with positive demand. -/
theorem freeCut_none (hc : ∀ x y, 0 ≤ C x y) (hw : ∀ x y, 0 ≤ D x y)
    (h : freeCut C D = none) :
    ¬ ∃ S : Finset V, 0 < cost (realWeights D) (cut S) ∧ cost (realWeights C) (cut S) = 0 := by
  rintro ⟨T, hD, hC⟩
  unfold realWeights at hD hC
  rw [← rationalCutCost_cast, Rat.cast_pos] at hD
  rw [← rationalCutCost_cast, Rat.cast_eq_zero] at hC
  have he := mt (zero_iff hw T).mpr hD.ne'
  obtain ⟨x, he⟩ := not_forall.mp he
  obtain ⟨y, he⟩ := not_forall.mp he
  obtain ⟨hp, hxy⟩ := Classical.not_imp.mp he
  obtain ⟨hx, hside⟩ := component_side hc hC x
  have hne : rationalCutCost D (capacityComponent C x) ≠ 0 := by
    intro hz
    exact hxy (hside y (((zero_iff hw _).mp hz x y hp).mp hx))
  have hpos : 0 < rationalCutCost D (capacityComponent C x) := by
    refine lt_of_le_of_ne ?_ hne.symm
    refine sum_nonneg fun u _ => sum_nonneg fun v _ => ?_
    split
    · exact le_rfl
    · exact hw u v
  have ha : (freeSeeds C D).Nonempty :=
    ⟨x, mem_filter.mpr ⟨mem_univ _, hpos, component_zero hc x⟩⟩
  simp [freeCut, ha] at h

end SC

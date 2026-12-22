import Algorithms.Graph.Sweep.Theory.Order
import Mathlib.Tactic.Linarith

/-! The two squared threshold families of the research draft. The upper
median makes an exact 50/50 split on a strict gap a lower-side cut. -/
namespace GraphAlgorithms.Sweep
open MatrixAlgorithms (Vec)
noncomputable section
open Finset

variable {n m : ℕ} {G : Graph n m} {π : Order n} {x : Vec n} {μ r : ℝ}
  {S : Finset (Fin n)} {k : ℕ}

def Median (x : Vec n) (μ : ℝ) : Prop :=
  2 * (univ.filter fun i => x i < μ).card ≤ n ∧
  2 * (univ.filter fun i => μ < x i).card ≤ n

def low (x : Vec n) (μ r : ℝ) := univ.filter fun i => r < (max (μ - x i) 0)^2

def high (x : Vec n) (μ r : ℝ) := univ.filter fun i => r < (max (x i - μ) 0)^2

def Threshold (x : Vec n) (μ : ℝ) (S : Finset (Fin n)) : Prop :=
  S.Nonempty ∧ ∃ r : ℝ, 0 ≤ r ∧ (S = low x μ r ∨ S = high x μ r)

def BestAt (G : Graph n m) (x : Vec n) (μ : ℝ) (S : Finset (Fin n)) : Prop :=
  Threshold x μ S ∧ ∀ T, Threshold x μ T → Cut.expansion G S ≤ Cut.expansion G T

private theorem below_of_sq {a : ℝ} (h : r < (max a 0)^2) (hr : 0 ≤ r) : 0 < a := by
  by_contra! ha
  rw [max_eq_right ha] at h
  norm_num at h
  exact (not_lt_of_ge hr) h

private theorem sq_lt_imp {a b : ℝ} (h : (max a 0)^2 < (max b 0)^2) : a < b := by
  by_contra! he
  exact (not_le.mpr h) (pow_le_pow_left₀ (le_max_right b 0) (max_le_max_right 0 he) 2)

private theorem sq_test {a b : ℝ} (hb : 0 ≤ b) :
    b^2 < (max a 0)^2 ↔ b < a := by
  constructor
  · intro h
    exact sq_lt_imp (a := b) (b := a) (by rw [max_eq_left hb]; exact h)
  · intro h
    rw [max_eq_left (hb.trans h.le)]
    exact pow_lt_pow_left₀ h hb (by decide)

theorem Threshold.candidate (hm : Median x μ) (hs : Threshold x μ S) : Candidate x S := by
  obtain ⟨nonempty,r,hr,hr'⟩ := hs
  suffices result : 2 * S.card ≤ n ∧ (Lower x S ∨ Lower x Sᶜ) by
    have hp := card_pos.mpr nonempty
    exact ⟨⟨hp, by omega⟩, result⟩
  rcases hr' with rfl|rfl
  · have sub : low x μ r ⊆ univ.filter fun i => x i < μ := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, sub_pos.mp (below_of_sq (mem_filter.mp hi).2 hr)⟩
    refine ⟨(Nat.mul_le_mul_left 2 (card_le_card sub)).trans hm.1, Or.inl ?_⟩
    intro i hi j hj
    simp only [low, mem_filter, mem_univ, true_and, not_lt] at hi hj
    have := sq_lt_imp (lt_of_le_of_lt hj hi)
    linarith
  · have sub : high x μ r ⊆ univ.filter fun i => μ < x i := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _, sub_pos.mp (below_of_sq (mem_filter.mp hi).2 hr)⟩
    refine ⟨(Nat.mul_le_mul_left 2 (card_le_card sub)).trans hm.2, Or.inr ?_⟩
    intro i hi j hj
    simp only [mem_compl, high, mem_filter, mem_univ, true_and, not_lt] at hi hj
    have := sq_lt_imp (lt_of_le_of_lt hi (not_le.mp hj))
    linarith

theorem median_at (sorted : Monotone (x ∘ π)) (z : Fin n) (hz : z.val = n/2) :
    Median x (x (π z)) := by
  have lo : (univ.filter fun i => x i < x (π z)) ⊆ pref π z.val := by
    intro i hi
    rw [mem_pref]
    by_contra! bad
    have le := sorted (show z ≤ π.symm i from bad)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at le
    exact (not_lt_of_ge le) (mem_filter.mp hi).2
  have hi : (univ.filter fun i => x (π z) < x i) ⊆ (pref π (z.val+1))ᶜ := by
    intro i h
    rw [mem_compl, mem_pref]
    intro bad
    have le := sorted (show π.symm i ≤ z from Fin.le_def.mpr (by omega))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at le
    exact (not_lt_of_ge le) (mem_filter.mp h).2
  have l := card_le_card lo
  have r := card_le_card hi
  rw [card_pref π z.isLt.le] at l
  rw [card_compl, card_pref π z.isLt, Fintype.card_fin] at r
  unfold Median
  omega

theorem Gap.threshold (g : Gap x π k) (sorted : Monotone (x ∘ π))
    (z : Fin n) (hz : z.val = n/2) : Threshold x (x (π z)) (side π k) := by
  have hl := g.lower sorted
  refine ⟨card_pos.mp (g.candidate sorted).1.1, ?_⟩
  obtain ⟨a,b,ha,hb,lt⟩ := g
  unfold side
  split
  · have le : x (π z) ≤ x (π a) := sorted (show z ≤ a from Fin.le_def.mpr (by omega))
    refine ⟨(x (π a)-x (π z))^2, sq_nonneg _, Or.inr ?_⟩
    ext i
    simp only [mem_compl, high, mem_filter, mem_univ, true_and, sq_test (sub_nonneg.mpr le),
      sub_lt_sub_iff_right]
    constructor
    · exact fun h => hl (π a) (by rw [mem_pref, π.symm_apply_apply]; omega) i h
    · intro h hi
      rw [mem_pref] at hi
      have bad := sorted (show π.symm i ≤ a from Fin.le_def.mpr (by omega))
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at bad
      exact (not_lt_of_ge bad) h
  · have le : x (π b) ≤ x (π z) := sorted (show b ≤ z from Fin.le_def.mpr (by omega))
    refine ⟨(x (π z)-x (π b))^2, sq_nonneg _, Or.inl ?_⟩
    ext i
    simp only [low, mem_filter, mem_univ, true_and, sq_test (sub_nonneg.mpr le),
      sub_lt_sub_iff_left]
    constructor
    · exact fun h => hl i h (π b) (by rw [mem_pref, π.symm_apply_apply]; omega)
    · intro h
      rw [mem_pref]
      by_contra! hi
      have bad := sorted (show b ≤ π.symm i from Fin.le_def.mpr (by omega))
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at bad
      exact (not_lt_of_ge bad) h

end
end GraphAlgorithms.Sweep

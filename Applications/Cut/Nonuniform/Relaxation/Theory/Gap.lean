import Applications.Cut.Nonuniform.Rounding.Theory.Basic
import Applications.Cut.Nonuniform.Relaxation.Theory.Minima

/-! The integrality-gap upper bound, with no optimizer or rounding hypotheses. -/
noncomputable section
open Finset
namespace SC

variable {V : Type} [Fintype V] [DecidableEq V] {C D : V → V → ℝ}

theorem demand_cut (hw : ∀ x y, 0 ≤ D x y) (hD : ∃ x y, x ≠ y ∧ 0 < D x y) :
    ∃ S : Finset V, 0 < cost D (cut S) := by
  obtain ⟨x, y, hxy, hp⟩ := hD
  refine ⟨{x}, ?_⟩
  exact lt_of_lt_of_le (by simpa [cut, Ne.symm hxy] using hp)
    (entry_le_cost hw (cut_nonneg {x}) x y)

theorem two_le_card_of_demand {V K : Type} [Fintype V] [Zero K] [LT K] {W : V → V → K}
    (h : ∃ x y, x ≠ y ∧ 0 < W x y) : 2 ≤ Fintype.card V := by
  obtain ⟨x, y, hxy, _⟩ := h
  have : Nontrivial V := ⟨x, y, hxy⟩
  exact Fintype.one_lt_card

/-- Nonuniform sparsest cut. For arbitrary nonnegative capacities and demands
with one positive off-diagonal demand, some optimal cut simultaneously realizes
the two-sided comparison with the infimum over normalized negative-type metrics. -/
theorem integrality_gap (C D : V → V → ℝ) (hc : ∀ x y, 0 ≤ C x y)
    (hw : ∀ x y, 0 ≤ D x y) (hD : ∃ x y, x ≠ y ∧ 0 < D x y) :
    ∃ S : Finset V, 0 < cost D (cut S) ∧
      (∀ T : Finset V, 0 < cost D (cut T) →
        cost C (cut S) / cost D (cut S) ≤ cost C (cut T) / cost D (cut T)) ∧
      sdpValue C D ≤ cost C (cut S) / cost D (cut S) ∧
      cost C (cut S) / cost D (cut S) ≤
        2415919104 * Real.sqrt (Real.log (Fintype.card V : ℝ)) * sdpValue C D := by
  have hn := two_le_card_of_demand hD
  rw [← loss_formula V]
  refine optimal_cut_of_rounding C D hc (demand_cut hw hD) _ ?_ ?_
  · exact div_pos (mul_pos (by norm_num) (amp_pos hn)) retention_pos
  · rintro d ⟨hd, he, n, v, hv⟩
    obtain ⟨S, hs, hk⟩ := nonuniform_sparsest_cut (v := v) hd hv hn hc hw
      (by rw [he]; norm_num)
    rw [he, mul_one, ← loss_formula V] at hk
    exact ⟨S, hs, hk⟩

end SC

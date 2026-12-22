import Algorithms.Matrix.Indexed.SparseCopy

/-! Undo a temporary sparse assignment by writing back the common
initial value. Memory changes made by the intervening client outside
the indexed cells survive the reset. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.SparseCopy
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V : Type} {n p : ℕ} {s t : D} {e : V ≃ Fin n}
    {xs : List V} {v : ℕ ⊕ ℝ}

theorem targets_bounds {j : ℕ} (h : j ∈ targets e p xs) : p ≤ j ∧ j < p+n := by
  obtain ⟨x,_,rfl⟩ := h
  dsimp only
  omega

theorem restored (blank : ∀ x, s.mem (p+(e x).val) = v)
    (reset : ∀ x ∈ xs, t.mem (p+(e x).val) = v)
    {j : ℕ} (other : j ∉ targets e p xs → t.mem j = s.mem j) : t.mem j = s.mem j := by
  by_cases h : j ∈ targets e p xs
  · obtain ⟨x,hx,rfl⟩ := h
    exact (reset x hx).trans (blank x).symm
  exact other h

end MatrixAlgorithms.Indexed.SparseCopy

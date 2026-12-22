import Algorithms.Matrix.Core.Theory.Types
import Mathlib.Data.List.Induction
import Mathlib.Data.List.OfFn

/-! A minimum that ignores zeros. The zero sentinel works for empty
arrays as well as all-zero arrays, with no positivity assumption. -/
noncomputable section
namespace MatrixAlgorithms.Order

def minNonzero (x y : ℝ) := if x = 0 then y else if y = 0 then x else min x y

structure LeastNonzero (xs : List ℝ) (x : ℝ) : Prop where
  member : x ≠ 0 → x ∈ xs
  lower : ∀ y ∈ xs, y ≠ 0 → x ≠ 0 ∧ x ≤ y

theorem LeastNonzero.append {xs : List ℝ} {x : ℝ} (h : LeastNonzero xs x) (y : ℝ) :
    LeastNonzero (xs ++ [y]) (minNonzero x y) := by
  by_cases hx : x = 0
  · subst x
    simp only [minNonzero,ite_true]
    refine ⟨fun _ => by simp,?_⟩
    intro z m nz
    rcases List.mem_append.mp m with m|m
    · exact ((h.lower z m nz).1 rfl).elim
    obtain rfl := List.mem_singleton.mp m
    exact ⟨nz,le_rfl⟩
  have mem := h.member hx
  by_cases hy : y = 0
  · subst y
    simp only [minNonzero,ite_eq_right hx,ite_true]
    refine ⟨fun _ => by simp [mem],?_⟩
    intro z m nz
    exact h.lower z (by simpa [nz] using m) nz
  have pick : minNonzero x y = x ∨ minNonzero x y = y := by
    simp only [minNonzero,ite_eq_right hx,ite_eq_right hy]
    exact min_choice _ _
  refine ⟨fun _ => by rcases pick with eq|eq <;> simp [eq,mem],?_⟩
  intro z m nz
  refine ⟨by rcases pick with eq|eq <;> simp [eq,hx,hy],?_⟩
  simp only [minNonzero,ite_eq_right hx,ite_eq_right hy]
  rcases List.mem_append.mp m with m|m
  · exact (min_le_left _ _).trans (h.lower _ m nz).2
  obtain rfl := List.mem_singleton.mp m
  exact min_le_right _ _

theorem leastNonzero_fold (xs : List ℝ) : LeastNonzero xs (xs.foldl minNonzero 0) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨fun ne => (ne rfl).elim,by simp⟩
  | append_singleton xs y ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ih.append y

def unitFactor (xs : List ℝ) :=
  let v := xs.foldl minNonzero 0
  if v = 0 then 1 else v

theorem unitFactor_ne (xs : List ℝ) : unitFactor xs ≠ 0 := by
  simp only [unitFactor]
  split <;> simp_all

theorem unitFactor_pos {xs : List ℝ} (h : ∀ x ∈ xs, 0 ≤ x) : 0 < unitFactor xs := by
  simp only [unitFactor]
  split
  · exact zero_lt_one
  next ne => exact lt_of_le_of_ne (h _ ((leastNonzero_fold xs).member ne)) (Ne.symm ne)

end MatrixAlgorithms.Order

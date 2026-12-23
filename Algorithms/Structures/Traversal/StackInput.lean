module
public import Algorithms.Structures.Traversal.Stack

/-! A stack is a reversed contiguous list. The top is the last used
cell of the slice. -/
@[expose] public section
namespace RAMLib.Algebraic.Stack
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r p : ℕ} {s : Data (model K less) r} {α : Type*} {enc : α → ℕ ⊕ K} {xs : List α}

theorem of_slice (h : OutputsSlice s.mem p (xs.reverse.map enc)) : Cells enc s p xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.reverse_cons,List.map_append,List.map_singleton] at h
    have last := h xs.length (by simp)
    rw [List.getElem_append_right (by simp : (xs.reverse.map enc).length ≤ xs.length)] at last
    refine ⟨by simpa using last,ih ?_⟩
    intro i hi
    have read := h i (by rw [List.length_append]; omega)
    rw [List.getElem_append_left hi] at read
    exact read

def image (enc : α → ℕ ⊕ K) (p : ℕ) (xs : List α) (j : ℕ) : ℕ ⊕ K :=
  ((xs.reverse.map enc)[j-p]?).getD (.inl 0)

theorem of_image (mem : ∀ j, p ≤ j → j < p+xs.length → s.mem j = image enc p xs j) :
    Cells enc s p xs := by
  apply of_slice
  intro i hi
  have lt : i < xs.length := by simpa using hi
  rw [mem _ (by omega) (by omega),image,Nat.add_sub_cancel_left,List.getElem?_eq_getElem hi]
  rfl

end RAMLib.Algebraic.Stack

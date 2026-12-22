module
public import Algorithms.Machine.Algebraic.Function
public import Mathlib.Data.List.OfFn

/-! Contiguous input and output slices for length-prefixed field vectors. -/
public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool} {w r n p : ℕ}

theorem splitCells {V : Type*} {mem : ℕ → V} {l t : List V} (h : OutputsSlice mem p (l ++ t)) :
    OutputsSlice mem p l ∧ OutputsSlice mem (p + l.length) t := by
  constructor
  · intro i hi
    have e := h i (by simp; omega)
    rw [List.getElem_append_left hi] at e
    exact e
  · intro i hi
    have e := h (l.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega : l.length ≤ l.length + i)] at e
    simpa [Nat.add_assoc] using e

theorem joinSlices {V : Type*} {mem : ℕ → V} {l r : List V} (left : OutputsSlice mem p l)
    (right : OutputsSlice mem (p+l.length) r) : OutputsSlice mem p (l ++ r) := by
  intro i hi
  by_cases h : i < l.length
  · rw [List.getElem_append_left h]
    exact left i h
  · rw [List.getElem_append_right (by omega : l.length ≤ i)]
    rw [show p+i = p+l.length+(i-l.length) by omega]
    exact right _ _

theorem vectorCells (x : Fin n → K) :
    (encList (less := less) encField).encode (List.ofFn x) =
      .inl n :: List.ofFn (fun i => Sum.inr (α := ℕ) (x i)) := by
  have h : (encField (K := K) (less := less)).encode =
      (fun x => [Sum.inr (α := ℕ) x]) := funext fun x => encField_encode x
  simp only [encList_encode,List.length_ofFn,h,← List.map_eq_flatMap,List.map_ofFn,
    Function.comp_def]

theorem vectorSlice {mem : ℕ → ℕ ⊕ K} {x : Fin n → K} :
    OutputsSlice mem p ((encList (less := less) encField).encode (List.ofFn x)) ↔
    mem p = .inl n ∧ ∀ i : Fin n, mem (p+1+i.val) = .inr (x i) := by
  rw [vectorCells,outputsSlice_cons]
  apply and_congr_right
  intro _
  constructor
  · intro h i
    simpa using h i.val (by simp)
  · intro h i hi
    simpa using h ⟨i, by simpa using hi⟩

theorem vectorResult {s : Data (model K less) r} {ret : Fin r} {x : Fin n → K}
    (ptr : s.regs ret = .inl p) (room : p+n < 2^w) (head : s.mem p = .inl n)
    (data : ∀ i : Fin n, s.mem (p+1+i.val) = .inr (x i)) :
    slice ret (encList encField) w (List.ofFn x) s := by
  refine ⟨p,ptr,by omega,by rw [vectorCells,List.length_cons,List.length_ofFn]; omega,
    vectorSlice.mpr ⟨head,data⟩,?_⟩
  rw [vectorCells]
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact decide_eq_true (show n < 2^w by omega)
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    rfl

end RAMLib.Algebraic

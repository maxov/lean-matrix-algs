import RAMLib.GenericRAM.Footprint
import RAMLib.Algebraic.Allocation
import RAMLib.Algebraic.Arithmetic
import RAMLib.Algebraic.Array
import RAMLib.Algebraic.Width
import RAMLib.Algebraic.Order
import RAMLib.Algebraic.Scan
import MatrixAlgorithms.Types
import Mathlib.Data.List.OfFn

/-!
# Common layouts for exact-real linear algebra

A vector uses Frontier's length-prefixed list encoding. Inside a kernel, `Holds` names the
first *entry* and excludes the header. Dimensions are read at runtime. The same fixed
register file suffices for the nested loops.
-/

namespace MatrixAlgorithms
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib
noncomputable section

abbrev D := Data real 24
abbrev Block := Code real 24
abbrev Reg := Fin 24
abbrev Cells := List (ℕ ⊕ ℝ)
abbrev vectorEnc : ValueEncoding real (List ℝ) := encList encReal

variable {α β : Type} {n w p : ℕ}

def initial (l : Cells) : D := (State.initList (M := real) (.inl 0) l).data

theorem initial_slice (l : Cells) : OutputsSlice (initial l).mem 0 l :=
  State.outputsSlice_initList (M := real) (r := 24) (.inl 0) l rfl

/-- A whole input. Only the standard initialized state is supplied for free. -/
def entry (enc : ValueEncoding real α) : Rep real 24 α :=
  fun w a s => 8 ≤ w ∧ InputFits w (enc.encode a) ∧ s = initial (enc.encode a)

/-- Reserve scratch after the entire input. No assumption on the scratch contents is needed. -/
def withSpace {α : Type} (a : ValueEncoding real α) : Rep real 24 α :=
  fun w x s => entry a w x s ∧ 2 * (a.encode x).length + 2 < 2 ^ w

theorem space_of_width {N w : ℕ} (h : Cslib.WordRAM.logWidth 8 N ≤ w) :
    8 ≤ w ∧ 16*N+15 < 2^w := by
  unfold Cslib.WordRAM.logWidth at h
  have small := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have hw : 2 ^ (Nat.log 2 N + 1 + 4) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_add] at hw
  omega

def Holds (s : D) (p : ℕ) (v : Vec n) : Prop :=
  ∀ i : Fin n, s.mem (p + i.val) = .inr (v i)

theorem split {s : D} {l r : Cells} (h : OutputsSlice s.mem p (l ++ r)) :
    OutputsSlice s.mem p l ∧ OutputsSlice s.mem (p + l.length) r := by
  constructor
  · intro i hi
    have e := h i (by simp; omega)
    rw [List.getElem_append_left hi] at e
    exact e
  · intro i hi
    have e := h (l.length + i) (by simp; omega)
    rw [List.getElem_append_right (by omega : l.length ≤ l.length + i)] at e
    simpa [Nat.add_assoc] using e

theorem vector_cells (x : Vec n) : vectorEnc.encode (List.ofFn x) =
    .inl n :: List.ofFn (fun i => Sum.inr (α := ℕ) (x i)) := by
  have h : encReal.encode = (fun x => [Sum.inr (α := ℕ) x]) := funext fun x => encField_encode x
  simp only [vectorEnc, encList_encode, List.length_ofFn, h, ← List.map_eq_flatMap,
    List.map_ofFn, Function.comp_def]

@[simp] theorem vector_length (x : Vec n) :
    (vectorEnc.encode (List.ofFn x)).length = n + 1 := by rw [vector_cells]; simp

theorem vector_slice {s : D} {x : Vec n} :
    OutputsSlice s.mem p (vectorEnc.encode (List.ofFn x)) ↔
      s.mem p = .inl n ∧ Holds s (p+1) x := by
  rw [vector_cells, outputsSlice_cons]
  apply and_congr_right
  intro _
  constructor
  · intro h i
    simpa using h i.val (by simp)
  · intro h i hi
    simpa using h ⟨i, by simpa using hi⟩

/-- Return a vector at any fitting pointer, including the length word when it is empty. -/
theorem vector_result {s : D} {ret : Reg} {x : Vec n} (ptr : s.regs ret = .inl p)
    (room : p + n < 2^w) (head : s.mem p = .inl n) (data : Holds s (p + 1) x) :
    RAMLib.Algebraic.slice ret vectorEnc w (List.ofFn x) s := by
  refine ⟨p, ptr, by omega, by rw [vector_length]; omega, vector_slice.mpr ⟨head, data⟩, ?_⟩
  rw [vector_cells]
  intro v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact decide_eq_true (show n < 2^w by omega)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
    rfl

theorem entry_init (enc : ValueEncoding real α) (size : α → ℕ) (x : α) (w : ℕ)
    (hw : Cslib.WordRAM.logWidth 8 (size x) ≤ w) (fit : InputFits w (enc.encode x)) :
    entry enc w x (initial (enc.encode x)) :=
  ⟨(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw, fit, rfl⟩

end
end MatrixAlgorithms

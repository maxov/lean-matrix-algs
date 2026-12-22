module
public import Algorithms.Machine.Traversal.StackInput
public import Algorithms.Machine.Record.Pop
public import Algorithms.Machine.Record.Build

/-! A stack of records stored in forward field order. The current
record may have a different size from those further down the stack.
Push and pop operate directly on the caller's chosen registers. -/
@[expose] public section
namespace RAMLib.Algebraic.Stack
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r p w : ℕ} {s t : Data (model K less) r} {α : Type*} {xs : List α}
    {ptr one : Fin r} {is : List (Fin r)}

theorem Cells.slice {enc : α → ℕ ⊕ K} (h : Cells enc s p xs) :
    OutputsSlice s.mem p (xs.reverse.map enc) := by
  induction xs with
  | nil => simp [OutputsSlice]
  | cons x xs ih =>
    rw [List.reverse_cons,List.map_append,List.map_singleton]
    refine joinSlices (ih h.2) ?_
    rw [List.length_map,List.length_reverse,outputsSlice_cons]
    exact ⟨h.1,by simp [OutputsSlice]⟩

variable {enc : α → List (ℕ ⊕ K)} {x : α}

def imageOf (enc : α → List (ℕ ⊕ K)) (xs : List α) := xs.reverse.flatMap enc

def Records (enc : α → List (ℕ ⊕ K)) (s : Data (model K less) r) (ptr : Fin r) (p : ℕ)
    (xs : List α) := Holds id s ptr p (imageOf enc xs).reverse

theorem records_iff : Records enc s ptr p xs ↔
    s.regs ptr = .inl (p+(imageOf enc xs).length) ∧ OutputsSlice s.mem p (imageOf enc xs) := by
  constructor
  · intro h
    exact ⟨by simpa using h.cursor,by simpa using h.cells.slice⟩
  rintro ⟨cur,mem⟩
  exact ⟨by simpa using cur,of_slice (by simpa using mem)⟩

omit [Field K] [DecidableEq K] in
@[simp] theorem imageOf_cons : imageOf enc (x::xs) = imageOf enc xs ++ enc x := by
  simp [imageOf]

theorem Records.keep (h : Records enc s ptr p xs) (reg : t.regs ptr = s.regs ptr)
    (mem : ∀ j, p ≤ j → j < p+(imageOf enc xs).length → t.mem j = s.mem j) :
    Records enc t ptr p xs :=
  Holds.keep h reg (by simpa using mem)

theorem Records.push (h : Records enc s ptr p xs) (unit : s.regs one = .inl 1)
    (sep : one ≠ ptr) (free : ptr ∉ is) (values : is.map s.regs = enc x)
    (room : p+(imageOf enc (x::xs)).length < 2^w) (valid : Record.Valid w (enc x)) :
    ∃ t, Exec w (Record.emit ptr one is) s t (2*is.length) ∧ Records enc t ptr p (x::xs) ∧
      Frame (M := model K less) {ptr}
        (Set.Ico (p+(imageOf enc xs).length) (p+(imageOf enc (x::xs)).length)) s t := by
  obtain ⟨cur,prev⟩ := records_iff.mp h
  have len : (enc x).length = is.length := by rw [← values,List.length_map]
  rw [imageOf_cons,List.length_append,← Nat.add_assoc,len] at room
  obtain ⟨t,go,done,top,keep,rest⟩ := Record.emit_spec is cur unit sep free room values valid
  refine ⟨t,go,records_iff.mpr ?_,keep,?_⟩
  · rw [imageOf_cons,List.length_append,← Nat.add_assoc,len]
    exact ⟨done,joinSlices (Record.keepSlice prev fun j _ hi => rest j (.inl hi)) top.slice⟩
  intro j hj
  rw [imageOf_cons,List.length_append,← Nat.add_assoc,len,Set.mem_Ico] at hj
  exact rest j (by simp only [not_and_or,not_lt,not_le] at hj; exact hj)

theorem Records.pop (h : Records enc s ptr p (x::xs)) (unit : s.regs one = .inl 1)
    (sep : one ≠ ptr) (free : ptr ∉ is) (fixed : one ∉ is) (nd : is.Nodup)
    (len : (enc x).length = is.length) (room : p+(imageOf enc (x::xs)).length < 2^w)
    (valid : Record.Valid w (enc x)) :
    ∃ t, Exec w (Record.pop ptr one is) s t (2*is.length) ∧ Records enc t ptr p xs ∧
      is.map t.regs = enc x ∧ Frame (M := model K less) (insert ptr {i | i ∈ is}) ∅ s t := by
  obtain ⟨cur,mem⟩ := records_iff.mp h
  rw [imageOf_cons] at mem
  rw [imageOf_cons,List.length_append,← Nat.add_assoc,len] at cur room
  obtain ⟨prev,top⟩ := splitCells mem
  have cells := (Record.unpack (s := s) (args := enc x) (tail := []) (by
    simpa using top : OutputsSlice s.mem (p+(imageOf enc xs).length) (enc x ++ []))).1
  obtain ⟨t,go,done,vals,keep,eq⟩ := Record.pop_spec is cur unit sep free fixed nd room len cells valid
  refine ⟨t,go,records_iff.mpr ⟨done,by rw [eq]; exact prev⟩,vals,?_,fun j _ => congrFun eq j⟩
  intro j hj
  simp only [Set.mem_insert_iff,Set.mem_ofPred_eq,not_or] at hj
  exact keep j hj.1 hj.2

end RAMLib.Algebraic.Stack

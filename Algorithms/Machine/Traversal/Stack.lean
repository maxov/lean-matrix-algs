module
public import Algorithms.Machine.Record.Basic

/-! A word or field stack with a next-free cursor. A conditional consumer
can inspect the top without moving the cursor and later discard it or
push more work. Only memory up to the cursor belongs to the stack. -/
@[expose] public section
namespace RAMLib.Algebraic.Stack
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p : ℕ} {s t : Data (model K less) r} {ptr one i : Fin r}
    {α : Type*} {enc : α → ℕ ⊕ K} {xs : List α} {x : α}

def Cells (enc : α → ℕ ⊕ K) (s : Data (model K less) r) (p : ℕ) : List α → Prop
  | [] => True
  | x::xs => s.mem (p+xs.length) = enc x ∧ Cells enc s p xs

structure Holds (enc : α → ℕ ⊕ K) (s : Data (model K less) r) (ptr : Fin r) (p : ℕ)
    (xs : List α) : Prop where
  cursor : s.regs ptr = .inl (p+xs.length)
  cells : Cells enc s p xs

theorem Cells.keep {r' : ℕ} {t : Data (model K less) r'} (h : Cells enc s p xs)
    (mem : ∀ j, p ≤ j → j < p+xs.length → t.mem j = s.mem j) : Cells enc t p xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at mem
    exact ⟨(mem _ (by omega) (by omega)).trans h.1,ih h.2 (fun j lo hi => mem j lo (by omega))⟩

theorem Holds.keep (h : Holds enc s ptr p xs) (reg : t.regs ptr = s.regs ptr)
    (mem : ∀ j, p ≤ j → j < p+xs.length → t.mem j = s.mem j) : Holds enc t ptr p xs :=
  ⟨reg.trans h.cursor,h.cells.keep mem⟩

def peek (ptr one i : Fin r) : Code (model K less) r :=
  .seq (.op (.alu .wordSub i ![ptr,one])) (.op (.load i i))

theorem Holds.peek (h : Holds enc s ptr p (x::xs)) (ho : s.regs one = .inl 1)
    (free : i ≠ ptr) (fit : p+xs.length+1 < 2^w) (valid : admissible w (enc x) = true) :
    ∃ t, Exec (M := model K less) w (Stack.peek ptr one i) s t 2 ∧ t.regs i = enc x ∧
      Holds enc t ptr p (x::xs) ∧ Frame {i} ∅ s t := by
  have hp : s.regs ptr = .inl (p+xs.length+1) := by rw [h.cursor,List.length_cons,Nat.add_assoc]
  let d := s.set i (.inl (p+xs.length))
  have sub : Exec (M := model K less) w (.op (.alu .wordSub i ![ptr,one])) s d 1 := exec_wordSub hp ho fit (by omega)
  have load := exec_read (dst := i) (show d.regs i = .inl (p+xs.length) by simp [d,Data.set])
    (v := enc x) h.cells.1 (by omega : p+xs.length < 2^w) valid
  have frame := (Frame.set s i (.inl (p+xs.length))).trans (Frame.set d i (enc x))
  exact ⟨_,sub.seq load,by simp [Data.set],h.keep (frame.reg _ free.symm)
    (fun j _ _ => frame.mem j (by simp)),frame⟩

theorem Holds.drop (h : Holds enc s ptr p (x::xs)) (ho : s.regs one = .inl 1)
    (fit : p+xs.length+1 < 2^w) :
    ∃ t, Exec (M := model K less) w (.op (.alu .wordSub ptr ![ptr,one])) s t 1 ∧
      Holds enc t ptr p xs ∧ Frame {ptr} ∅ s t := by
  have hp : s.regs ptr = .inl (p+xs.length+1) := by rw [h.cursor,List.length_cons,Nat.add_assoc]
  exact ⟨_,exec_wordSub hp ho fit (by omega),⟨by simp [Data.set],h.cells.2.keep
    (fun _ _ _ => rfl)⟩,Frame.set ..⟩

theorem Holds.push (h : Holds enc s ptr p xs) (ho : s.regs one = .inl 1)
    (sep : one ≠ ptr) (free : i ≠ ptr) (src : s.regs i = enc x)
    (fit : p+xs.length+1 < 2^w) (valid : admissible w (enc x) = true) :
    ∃ t, Exec (M := model K less) w (Record.emit ptr one [i]) s t 2 ∧ Holds enc t ptr p (x::xs) ∧
      Frame (M := model K less) {ptr} {p+xs.length} s t := by
  obtain ⟨t,e,last,cell,keep,mem⟩ := Record.emit_spec [i] h.cursor ho sep (by simp [free.symm])
    fit (by simp [src] : [i].map s.regs = [enc x]) (by simp [Record.Valid,valid])
  refine ⟨t,e,⟨?_,cell.1,h.cells.keep (fun j _ hj => mem j (.inl hj))⟩,keep,?_⟩
  · simpa [Nat.add_assoc] using last
  intro j hj
  change j ≠ p+xs.length at hj
  exact mem j (by simp; omega)

end RAMLib.Algebraic.Stack

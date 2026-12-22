module
public import Algorithms.Foundations.Sequence.Discovery
public import Algorithms.Machine.Traversal.Stack
public import Algorithms.Machine.Algebraic.Scan

/-! Push a nonempty list head. Zero is reserved for visited keys,
one for the empty list. Every actual address is above both sentinels. -/
@[expose] public section
namespace RAMLib.Algebraic.Stack
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p : ℕ} {s : Data (model K less) r} {ptr one i : Fin r}
    {α : Type} {addr : α → ℕ} {xs : List α} {x : Option α}

def link (addr : α → ℕ) (x : Option α) := (x.map addr).getD 1

def pushLink (ptr one i : Fin r) : Code (model K less) r :=
  .branch (belowLength one i) (Record.emit ptr one [i]) .skip

theorem Holds.pushLink (h : Holds (Sum.inl ∘ addr) s ptr p xs) (ho : s.regs one = .inl 1)
    (sep : one ≠ ptr) (free : i ≠ ptr) (src : s.regs i = .inl (link addr x))
    (room : p+(Search.push x xs).length < 2^w) (bound : 1 < 2^w)
    (valid : ∀ j, 1 < addr j ∧ addr j < 2^w) :
    ∃ t, ExecWithin w (Stack.pushLink ptr one i) s t 3 ∧
      Holds (Sum.inl ∘ addr) t ptr p (Search.push x xs) ∧
      Frame (M := model K less) {ptr} {p+xs.length} s t := by
  cases x with
  | none =>
    have test := wordLt_eval bound bound ho src
    exact ⟨s,⟨2,by decide,.branch_neg (test.trans (by decide)) .skip⟩,h,.refl _⟩
  | some a =>
    have test := wordLt_eval bound (valid a).2 ho src
    have fit : p+xs.length+1 < 2^w := by simpa [Search.push,Nat.add_assoc] using room
    obtain ⟨t,run,out,fr⟩ := h.push (x := a) ho sep free src fit (decide_eq_true (valid a).2)
    exact ⟨t,⟨3,le_rfl,.branch_pos (test.trans (by simp [(valid a).1])) run⟩,out,fr⟩

end RAMLib.Algebraic.Stack

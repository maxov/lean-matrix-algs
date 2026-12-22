module
public import Algorithms.Machine.Record.Basic

/-! Lookup of a fixed-width record in a contiguous input slice. -/
public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r n p : ℕ} {s : Data (model K less) r} {α : Type*} {enc : α → List (ℕ ⊕ K)}
    {xs : List α}

theorem atIndex (data : OutputsSlice s.mem p (xs.flatMap enc))
    (size : ∀ x, (enc x).length = n) (j : ℕ) (lt : j < xs.length) :
    Packed s (p+j*n) (enc xs[j]) := by
  induction xs generalizing p j with
  | nil => simp at lt
  | cons x xs ih =>
    rw [List.flatMap_cons] at data
    obtain ⟨first,rest⟩ := unpack data
    cases j with
    | zero => simpa using first
    | succ j =>
      rw [List.getElem_cons_succ,Nat.succ_mul,Nat.add_comm (j*n),← Nat.add_assoc]
      rw [size] at rest
      exact ih rest j (Nat.lt_of_succ_lt_succ lt)

end RAMLib.Algebraic.Record

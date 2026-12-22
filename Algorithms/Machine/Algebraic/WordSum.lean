module
public import Algorithms.Machine.Algebraic.Arithmetic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Accumulate a static list of word operands. A bound on the
result suffices for every intermediate addition, including repeats. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {ι : Type*} {r w n : ℕ} {s : Data (model K less) r} {dst : Fin r}

def wordSum (dst : Fin r) : List (Fin r) → Code (model K less) r
  | [] => .skip
  | i::is => .seq (.op (.alu .wordAdd dst ![dst,i])) (wordSum dst is)

theorem wordSum_spec (is : List ι) (src : ι → Fin r) (v : ι → ℕ) (base : s.regs dst = .inl n)
    (input : ∀ i, s.regs (src i) = .inl (v i)) (free : ∀ i, src i ≠ dst)
    (fit : n+(is.map v).sum < 2^w) :
    ∃ t, Exec w (wordSum dst (is.map src)) s t is.length ∧
      t.regs dst = .inl (n+(is.map v).sum) ∧ Frame {dst} ∅ s t := by
  induction is generalizing n s with
  | nil => exact ⟨s,.skip,base,.refl _⟩
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,← Nat.add_assoc] at fit ⊢
    have go := exec_wordAdd (dst := dst) base (input i) (by omega : n+v i < 2^w)
    obtain ⟨t,run,out,fr⟩ := ih (s := s.set dst (.inl (n+v i))) (n := n+v i)
      (by simp [Data.set]) (fun j => (Function.update_of_ne (free j) _ _).trans (input j)) fit
    rw [List.length_cons,Nat.add_comm]
    exact ⟨t,go.seq run,out,(Frame.set ..).trans fr⟩

end RAMLib.Algebraic

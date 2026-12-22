module

public import Algorithms.Machine.Algebraic.Arithmetic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! Multiply a word by a fixed list of positive factors. The accumulator
may start at zero. Each operand must fit, but the final bound controls
all intermediate products. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w n : ℕ} {s : Data (model K less) r} {dst : Fin r}

def wordProduct (dst : Fin r) : List (Fin r) → Code (model K less) r
  | [] => .skip
  | i::is => .seq (.op (.alu .wordMul dst ![dst,i])) (wordProduct dst is)

theorem wordProduct_spec (is : List (Fin r)) (vs : List ℕ) (base : s.regs dst = .inl n)
    (input : is.map s.regs = vs.map Sum.inl) (free : dst ∉ is)
    (factors : ∀ v ∈ vs, 0 < v ∧ v < 2^w) (fit : n*vs.prod < 2^w) :
    ∃ t, Exec w (wordProduct dst is) s t is.length ∧
      t.regs dst = .inl (n*vs.prod) ∧ Frame {dst} ∅ s t := by
  induction is generalizing n s vs with
  | nil =>
    cases vs with
    | nil => exact ⟨s,.skip,by simpa using base,.refl _⟩
    | cons => simp at input
  | cons i is ih =>
    cases vs with
    | nil => simp at input
    | cons v vs =>
      simp only [List.map_cons,List.cons.injEq] at input
      simp only [List.mem_cons,not_or] at free
      obtain ⟨pos,small⟩ := factors v (.head _)
      have later (a) (h : a ∈ vs) := factors a (.tail _ h)
      have nonzero : 0 < vs.prod := List.prod_pos (fun a ha => (later a ha).1)
      rw [List.prod_cons,← Nat.mul_assoc] at fit
      have room := lt_of_le_of_lt (Nat.le_mul_of_pos_right (n*v) nonzero) fit
      have go := exec_wordMul (dst := dst) base input.1
        ((Nat.le_mul_of_pos_right n pos).trans_lt room) small room
      let d := s.set dst (.inl (n*v))
      have eq : is.map d.regs = vs.map Sum.inl := by
        rw [← input.2]
        exact List.map_congr_left (fun a ha => Function.update_of_ne
          (show a ≠ dst from fun e => free.2 (e ▸ ha)) _ _)
      obtain ⟨t,run,out,fr⟩ := ih (s := d) vs (n := n*v) (by simp [d,Data.set])
        eq free.2 later fit
      rw [List.length_cons,Nat.add_comm,List.prod_cons,← Nat.mul_assoc]
      exact ⟨t,go.seq run,out,(Frame.set ..).trans fr⟩

end RAMLib.Algebraic

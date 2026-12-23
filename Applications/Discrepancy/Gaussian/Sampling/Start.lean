import Applications.Discrepancy.Gaussian.Sampling.Loop

/-! Derive the layout from the sole input dimension. No sample,
power or coefficient is part of the input. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k : ℕ} {s a t : X} {A : Table n} {x : ℚ} {c : Fin (n+1)}

structure Setup (s : X) (n : ℕ) : Prop where
  dim : s.regs 32 = .inl n
  len : s.regs 33 = .inl (n+1)
  size : s.regs 34 = .inl (n*n)
  one : s.regs 35 = .inl 1
  re : s.regs 36 = .inl 2
  im : s.regs 37 = .inl (imag n)
  ret : s.regs 46 = .inl (first n)
  grid : s.regs 47 = .inl (gridEnd n)

def init : Prog :=
  .seq (.op (.load 32 0)) <| .seq (.op (.const 35 (.word 1))) <|
  .seq (.op (.alu .wordAdd 33 ![32,35])) <| .seq (.op (.alu .wordMul 34 ![32,32])) <|
  .seq (.op (.const 36 (.word 2))) <| .seq (.op (.alu .wordAdd 37 ![36,34])) <|
  .seq (.op (.alu .wordAdd 37 ![37,35])) <| .seq (.op (.alu .wordAdd 46 ![37,34])) <|
  .seq (.op (.const 8 (.word 3))) <| .seq (.op (.alu .wordMul 47 ![33,33])) <|
  .seq (.op (.alu .wordAdd 47 ![8,47])) (.op (.alu .wordAdd 46 ![46,47]))

theorem init_spec (zero : s.regs 0 = .inl 0) (cells : OutputsSlice s.mem 0 (input.encode ⟨n,A⟩))
    (fit : first n+(n+1) < 2^w) :
    ∃ t, Exec w init s t 12 ∧ Setup t n ∧ Stored t w 2 (imag n) A := by
  have last : first n < 2^w := by omega
  have room : work n < 2^w := by unfold first at last; omega
  obtain ⟨head,mat⟩ := data cells room
  have small : n+1 < 2^w := by omega
  have dim : n < 2^w := by omega
  unfold first work imag gridEnd MatrixAlgorithms.Elimination.lastCell at fit
  refine ⟨_,thenDo 11 (exec_read zero head (Nat.two_pow_pos w) (decide_eq_true dim)) <|
    thenDo 10 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 9 (exec_wordAdd (u := n) (v := 1) rfl rfl small) <|
    thenDo 8 (exec_wordMul (i := n) (j := n) rfl rfl dim dim (by omega)) <|
    thenDo 7 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 6 (exec_wordAdd (u := 2) (v := n*n) rfl rfl (by omega)) <|
    thenDo 5 (exec_wordAdd (u := 2+n*n) (v := 1) rfl rfl (by omega)) <|
    thenDo 4 (exec_wordAdd (u := imag n) (v := n*n) rfl rfl room) <|
    thenDo 3 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 2 (exec_wordMul (i := n+1) (j := n+1) rfl rfl small small (by omega)) <|
    thenDo 1 (exec_wordAdd (u := 3) (v := (n+1)*(n+1)) rfl rfl (by omega))
      (exec_wordAdd (u := work n) (v := gridEnd n) rfl rfl last),
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,mat.keep rfl⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Sampling

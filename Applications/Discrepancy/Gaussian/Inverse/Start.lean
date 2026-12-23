import Applications.Discrepancy.Gaussian.Inverse.Call

/-! The dimension word determines all lengths, bases and strides. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Double
open Matrix MatrixAlgorithms.Dense
open MatrixDiscrepancy.RationalProjector.RowSelect.RAM (High invertGram invert_spec)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p q b r : ℕ} {s a t : X} {A : Table n} {x : G}

def init : Prog :=
  .seq (.op (.load 24 0)) <| .seq (.op (.const 25 (.word 1))) <|
  .seq (.op (.const 26 (.word 2))) <| .seq (.op (.alu .wordMul 28 ![24,24])) <|
  .seq (.op (.alu .wordAdd 27 ![26,28])) <| .seq (.op (.alu .wordAdd 27 ![27,25])) <|
  .seq (.op (.alu .wordAdd 35 ![27,28])) <| .seq (.op (.alu .wordAdd 31 ![24,24])) <|
  .seq (.op (.alu .wordMul 29 ![31,31])) <| .seq (.op (.alu .wordAdd 36 ![35,29])) <|
  .seq (.op (.alu .wordMul 37 ![31,24])) <| .seq (.op (.alu .wordAdd 37 ![36,37]))
    (.op (.const 30 (.word 0)))

theorem init_spec (zero : s.regs 0 = .inl 0) (cells : OutputsSlice s.mem 0 (input.encode ⟨n,A⟩))
    (fit : limit n < 2^w) :
    ∃ t, Exec w init s t 13 ∧ Header t n ∧ t.mem = s.mem := by
  have sp : MatrixAlgorithms.Elimination.Space w (n+n) (work n) (dest n) := ⟨le_rfl,fit⟩
  have wide := sp.fits.1
  have dim : n < 2^w := by omega
  have dst : dest n < 2^w := (Nat.le_add_right ..).trans_lt fit
  have src : work n < 2^w := (Nat.le_add_right ..).trans_lt dst
  have bottom : dest n+(n+n)*n < 2^w := by
    unfold limit MatrixAlgorithms.Elimination.scratch at fit
    have := Nat.mul_le_mul_left (n+n) (Nat.le_add_right n n)
    omega
  have head := (lengths cells).1
  have small := src
  unfold work imag at small
  exact ⟨_,thenDo 12 (exec_read zero head (Nat.two_pow_pos w) (decide_eq_true dim)) <|
    thenDo 11 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 10 (exec_word (by omega : 2 < 2^w)) <|
    thenDo 9 (exec_wordMul (i := n) (j := n) rfl rfl dim dim (by omega)) <|
    thenDo 8 (exec_wordAdd (u := 2) (v := n*n) rfl rfl (by omega)) <|
    thenDo 7 (exec_wordAdd (u := 2+n*n) (v := 1) rfl rfl (by omega)) <|
    thenDo 6 (exec_wordAdd (u := imag n) (v := n*n) rfl rfl src) <|
    thenDo 5 (exec_wordAdd (u := n) (v := n) rfl rfl wide) <|
    thenDo 4 (exec_wordMul (i := n+n) (j := n+n) rfl rfl wide wide sp.fits.2.1) <|
    thenDo 3 (exec_wordAdd (u := work n) (v := square n) rfl rfl dst) <|
    thenDo 2 (exec_wordMul (i := n+n) (j := n) rfl rfl wide dim (by omega)) <|
    thenDo 1 (exec_wordAdd (u := dest n) (v := (n+n)*n) rfl rfl bottom)
      (exec_word (Nat.two_pow_pos w)),⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Double

import Algorithms.Matrix.RowMajor.Layout

/-! The common inner loop for Gauss-Jordan and Schur updates. Register 8
contains a row multiplier. Read both matrix entries before producing the new one. -/
namespace MatrixAlgorithms.Dense
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p : ℕ} {s : D} {A : Mat n n} {k : Fin n} {z : ℝ}

def addRow : Block :=
  .seq (.op (.alu .wordMod 9 ![3,14])) <|
  .seq (.op (.alu .wordMul 10 ![14,17])) <| .seq (.op (.alu .wordAdd 9 ![9,10])) <|
  .seq (loadAt 9 9 6 9) <| .seq (.op (.alu .mul 8 ![8,9])) <|
  .seq (loadAt 9 9 6 3) (.op (.alu .add 8 ![9,8]))

theorem addRow_spec (l : Fin (n*n)) (cur : s.regs 3 = .inl l.val)
    (dim : s.regs 14 = .inl n) (base : s.regs 6 = .inl p) (idx : s.regs 17 = .inl k.val)
    (coeff : s.regs 8 = .inr z) (data : Holds s p (flat A)) (fit : p+n*n < 2^w) :
    ∃ d, Exec w addRow s d 9 ∧ d.regs 8 = .inr (flat A l + z*A k l.modNat) ∧
      d.regs 3 = .inl l.val ∧ Keep s d ∧ d.mem = s.mem := by
  let j := l.modNat
  have off := offset_lt k j
  have hn : n < 2^w := by nlinarith
  have hl : l.val < 2^w := by omega
  unfold addRow
  refine ⟨_,thenDo 8 (exec_wordMod cur dim hl hn (Nat.zero_lt_of_lt k.isLt)) <|
    thenDo 7 (exec_wordMul (i := n) (j := k.val) (by exact dim) (by exact idx)
      hn (k.isLt.trans hn) (by omega)) <|
    thenDo 6 (exec_wordAdd (u := j.val) (v := n*k.val) rfl rfl (by omega)) <|
    thenDo 4 (exec_loadFieldAt (a := p) (i := j.val+n*k.val) (by exact base) rfl (by omega)
      (cell data k j)) <|
    thenDo 3 (exec_mul (x := z) (y := A k j) (by exact coeff) rfl) <|
    thenDo 1 (exec_loadFieldAt (a := p) (i := l.val) (by exact base) (by exact cur) (by omega) (data l))
      (exec_add (x := flat A l) (y := z * A k j) rfl rfl),rfl,cur,?_,rfl⟩
  intro r hr
  obtain ⟨_,b,c,f,_⟩ := protected_ne hr
  simp [Data.set,b,c,f]

end
end MatrixAlgorithms.Dense

import Algorithms.Discrepancy.Gaussian.Theory.Inverse.Index

import Algorithms.Discrepancy.Gaussian.Determinant.Work
import Algorithms.Discrepancy.Projection.Matrix.Inv
import Algorithms.Machine.Algebraic.Order

/-! Divide a row-major index by the doubled stride, reduce both
coordinates modulo n, and fetch one Gaussian entry. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Double
open Matrix MatrixAlgorithms.Dense
open MatrixDiscrepancy.RationalProjector.RowSelect.RAM (High invertGram invert_spec)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p q b r : ℕ} {s a t : X} {A : Table n} {x : G}

def locate : Prog :=
  .seq (.op (.alu .wordDiv 9 ![3,31])) <| .seq (.op (.alu .wordMod 10 ![3,31])) <|
  .seq (.op (.alu .wordMod 11 ![9,24])) <| .seq (.op (.alu .wordMod 12 ![10,24])) <|
  .seq (.op (.alu .wordMul 13 ![24,11])) (.op (.alu .wordAdd 13 ![12,13]))

theorem locate_spec (z : Fin ((n+n)*(n+n))) (idx : s.regs 3 = .inl z.val)
    (dim : s.regs 24 = .inl n) (stride : s.regs 31 = .inl (n+n))
    (fit : (n+n)*(n+n) < 2^w) :
    ∃ t, Exec w locate s t 6 ∧ t.regs 9 = .inl z.divNat.val ∧ t.regs 10 = .inl z.modNat.val ∧
      t.regs 13 = .inl (finProdFinEquiv (small z.divNat,small z.modNat)).val ∧
      Frame {9,10,11,12,13} ∅ s t := by
  let i := z.divNat
  let j := z.modNat
  have h := (Nat.le_mul_self _).trans_lt fit
  have hn : n < 2^w := by omega
  have hi := i.isLt.trans h
  have hj := j.isLt.trans h
  have pos : 0 < n := by have := i.isLt; omega
  have lt := (offset_lt (small i) (small j)).trans_le (Nat.mul_le_mul (Nat.le_add_right n n)
    (Nat.le_add_right n n))
  have room := lt.trans fit
  have aux : ∃ t, Exec w locate s t 6 ∧ t.regs 9 = .inl i.val ∧ t.regs 10 = .inl j.val ∧
      t.regs 13 = .inl (finProdFinEquiv (small i,small j)).val :=
    ⟨_,thenDo 5 (exec_wordDiv idx stride (z.isLt.trans fit) h (by omega)) <|
      thenDo 4 (exec_wordMod (i := z.val) (j := n+n) (by exact idx) (by exact stride)
        (z.isLt.trans fit) h (by omega)) <|
      thenDo 3 (exec_wordMod (i := i.val) (j := n) rfl (by exact dim) hi hn pos) <|
      thenDo 2 (exec_wordMod (i := j.val) (j := n) rfl (by exact dim) hj hn pos) <|
      thenDo 1 (exec_wordMul (i := n) (j := (small i).val) (by exact dim) rfl hn
        ((small i).isLt.trans hn) (by omega))
        (exec_wordAdd (u := (small j).val) (v := n*(small i).val) rfl rfl room),
      rfl,rfl,rfl⟩
  obtain ⟨_,go,u⟩ := aux
  exact ⟨_,go,u.1,u.2.1,u.2.2,Frame.scratch go.within _ (by decide)⟩

def get : Prog := .seq (loadAt 14 17 26 13) (loadAt 15 17 27 13)

theorem get_spec (z : Fin (n*n)) (idx : s.regs 13 = .inl z.val) (re : s.regs 26 = .inl p)
    (im : s.regs 27 = .inl q) (mat : Stored s w p q A) :
    ∃ t, Exec w get s t 4 ∧ Pair t 14 15 (flat A z) ∧ Frame {14,15,17} ∅ s t := by
  have l := mat.re.fit
  have r := mat.im.fit
  have aux : ∃ t, Exec w get s t 4 ∧ Pair t 14 15 (flat A z) :=
    ⟨_,thenDo 2 (exec_loadFieldAt re idx (by omega) (mat.re.cell z))
      (exec_loadFieldAt (a := q) (i := z.val) (by exact im) (by exact idx)
        (by omega) (mat.im.cell z)),rfl,rfl⟩
  obtain ⟨_,go,z⟩ := aux
  exact ⟨_,go,z,Frame.scratch go.within _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Double

import Algorithms.Laplacian.Factor.Common.Pool
import Algorithms.Laplacian.Factor.Storage.Step.Scatter

namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {M l n q : ℕ} {x : Arena (n+1) M} {s : D} {src : Source} {k : Fin (n+1)}

def feed : Block :=
  .seq (.op (.alu .wordMul 11 ![23,19])) <|
  .seq (.op (.alu .wordSub 5 ![17,23])) <|
  .seq (.op (.alu .wordSub 5 ![5,1])) <|
  .seq (.op (.load 5 5)) <|
  .seq (.op (.copy 17 5)) <|
  .seq (.op (.alu .wordAdd 4 ![15,19])) <|
  .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (.op (.alu .wordAdd 4 ![4,11])) <|
  .seq (.op (.alu .wordAdd 4 ![4,11])) <|
  .seq (.op (.alu .wordAdd 4 ![4,11])) <|
  .seq (.op (.alu .wordAdd 4 ![4,23])) (.op (.copy 18 14))

theorem feed_spec (h : Ready x k s) (size : s.regs 19 = .inl M) (rem : s.regs 14 = .inl q)
    (len : s.regs 2 = .inl l) (radix : ReadyRadix src x s)
    (hq : q ≤ n+1) (fit : x.high < 2^src.width) :
    ∃ t, Exec src.width feed s t 12 ∧ t.regs 5 = .inl (2^src.bits) ∧
      t.regs 17 = .inl (2^src.bits) ∧ t.regs 4 = .inl x.scratch ∧ t.regs 18 = .inl q ∧
      Header x t ∧ t.regs 2 = .inl l ∧ t.regs 15 = .inl x.wt ∧ t.regs 16 = .inl x.ends ∧
      t.mem = s.mem := by
  have eq := x.layout
  have limit : x.scratch < 2^src.width := by omega
  have room : x.factor+1+(n+1)*M+(n+1)*M+(n+1)*M < 2^src.width := lt_of_le_of_lt (Nat.le_add_right _ (n+1)) limit
  have r₃ := lt_of_le_of_lt (Nat.le_add_right (x.factor+1+(n+1)*M+(n+1)*M) ((n+1)*M)) room
  have r₂ := lt_of_le_of_lt (Nat.le_add_right (x.factor+1+(n+1)*M) ((n+1)*M)) r₃
  have r₁ := lt_of_le_of_lt (Nat.le_add_right (x.factor+1) ((n+1)*M)) r₂
  have r₀ := lt_of_le_of_lt (Nat.le_add_right x.factor 1) r₁
  have small : q < 2^src.width := by omega
  refine ⟨_,thenDo 11 (exec_wordMul h.dim size (by omega) (by omega) (by omega)) <|
    thenDo 10 (back (i := x.pool) (j := (n+1)) (by exact h.mark) (by exact h.dim) (by omega)) <|
    thenDo 9 (exec_wordSub (i := x.pool) (j := 1) rfl (by exact h.one) (by omega) (by omega)) <|
    thenDo 8 (exec_read (a := x.pool-1) (v := .inl (2^src.bits)) rfl (by exact radix)
      (by omega) (decide_eq_true src.fits)) <|
    thenDo 7 (exec_copy (n := 2^src.bits) rfl src.fits) <|
    thenDo 6 (exec_wordAdd (u := x.wt) (v := M) (by exact h.weight) (by exact size) r₀) <|
    thenDo 5 (exec_wordAdd (u := x.factor) (v := 1) rfl (by exact h.one) r₁) <|
    thenDo 4 (exec_wordAdd (u := x.factor+1) (v := (n+1)*M) rfl rfl r₂) <|
    thenDo 3 (exec_wordAdd (u := x.factor+1+(n+1)*M) (v := (n+1)*M) rfl rfl r₃) <|
    thenDo 2 (exec_wordAdd (u := x.factor+1+(n+1)*M+(n+1)*M) (v := (n+1)*M) rfl rfl room) <|
    thenDo 1 (exec_wordAdd (u := piv x.factor ((n+1)*M)) (v := (n+1)) rfl (by exact h.dim) limit)
      (exec_copy (n := q) (by exact rem) small),rfl,rfl,rfl,rfl,
      ⟨⟨h.one,h.lengths,h.labels,h.weights,h.dim⟩,h.zero,size⟩,len,h.weight,h.lab,rfl⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

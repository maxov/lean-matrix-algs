import Algorithms.Matrix.Sparse.Encoding

/-! Coordinate arrays and the vector immediately after them.
These blocks only locate data and leave the entire memory unchanged. -/
namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {s : D} {w z : ℕ}

def locate : Block :=
  .seq Vector.header <| .seq (.op (.const 7 (.word 1))) <|
  .seq (.op (.alu .wordAdd 5 ![5,1])) <| .seq (.op (.alu .wordAdd 6 ![5,2])) <|
  .seq (.op (.alu .wordAdd 6 ![6,1])) <| .seq (.op (.alu .wordAdd 14 ![6,2]))
  (.op (.alu .wordAdd 12 ![14,1]))

structure Located (s : D) (z : ℕ) : Prop extends Bounds s z where
  zero : s.regs 0 = .inl 0
  row : s.regs 7 = .inl 1
  col : s.regs 5 = .inl (columns z)
  val : s.regs 6 = .inl (weights z)
  h : s.regs 14 = .inl (height z)
  w : s.regs 12 = .inl (width z)

theorem locate_spec (zero : s.regs 0 = .inl 0) (num : s.mem 0 = .inl z)
    (fit : width z < 2^w) :
    ∃ d, Exec w locate s d 10 ∧ Located d z ∧ d.mem = s.mem := by
  unfold width height weights columns at fit
  have head := Vector.header_spec zero num (by omega : z+1 < 2^w)
  unfold locate
  refine ⟨_, thenDo 6 head <| thenDo 5 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 4 (exec_wordAdd (u := z+1) (v := 1) ?_ ?_ (by omega)) <|
    thenDo 3 (exec_wordAdd (u := z+2) (v := z) ?_ ?_ (by omega)) <|
    thenDo 2 (exec_wordAdd (u := z+2+z) (v := 1) ?_ ?_ (by omega)) <|
    thenDo 1 (exec_wordAdd (u := z+2+z+1) (v := z) ?_ ?_ (by omega))
      (exec_wordAdd (u := height z) (v := 1) ?_ ?_ fit), ?_, rfl⟩
  all_goals first | rfl | exact ⟨⟨rfl,rfl⟩, zero, rfl,rfl,rfl,rfl,rfl⟩

/-- Resolve the right operand and the first cell after it. Additional operands
can follow, so no destination cell has been written yet. -/
def prepare : Block :=
  .seq locate <| .seq (.op (.load 14 14)) <| .seq (.op (.load 16 12)) <|
  .seq (.op (.alu .wordAdd 12 ![12,1])) (.op (.alu .wordAdd 16 ![12,16]))

structure Prepared (a : Input) (d : D) : Prop extends Bounds d a.z where
  zero : d.regs 0 = .inl 0
  row : d.regs 7 = .inl 1
  col : d.regs 5 = .inl (columns a.z)
  val : d.regs 6 = .inl (weights a.z)
  vec : d.regs 12 = .inl (width a.z+1)
  rows : d.regs 14 = .inl a.m
  endPtr : d.regs 16 = .inl (size a)

theorem prepare_spec (a : Input) (zero : s.regs 0 = .inl 0) (num : s.mem 0 = .inl a.z)
    (hm : s.mem (height a.z) = .inl a.m) (hn : s.mem (width a.z) = .inl a.n)
    (fit : size a+1+a.m < 2^w) :
    ∃ d, Exec w prepare s d 14 ∧ Prepared a d ∧ d.mem = s.mem := by
  have wm : a.m < 2^w := by omega
  unfold size at fit
  have wn : a.n < 2^w := by omega
  have hw : width a.z < 2^w := by omega
  obtain ⟨t, start, h, mem⟩ := locate_spec zero num hw
  have rows := exec_read (dst := 14) h.h ((congrFun mem _).trans hm)
    (by unfold width at hw; omega : height a.z < 2^w) (decide_eq_true wm)
  have cols := exec_read (s := t.set 14 (.inl a.m)) (dst := 16) (addr := 12) (v := .inl a.n)
    (by exact h.w) ((congrFun mem _).trans hn) hw (decide_eq_true wn)
  let u := (t.set 14 (.inl a.m)).set 16 (.inl a.n)
  have base := exec_wordAdd (x := u) (dst := 12) (a := 12) (b := 1) (u := width a.z) (v := 1)
    (by exact h.w) (by exact h.one) (by omega : width a.z + 1 < 2^w)
  have endInput := exec_wordAdd (x := u.set 12 (.inl (width a.z+1))) (dst := 16)
    (a := 12) (b := 16) (u := width a.z+1) (v := a.n) rfl rfl
    (by unfold size; omega : size a < 2^w)
  exact ⟨_, start.seq (rows.seq (cols.seq (base.seq endInput))),
    ⟨⟨h.one,h.len⟩,h.zero,h.row,h.col,h.val,rfl,rfl,rfl⟩,mem⟩

end
end MatrixAlgorithms.COO

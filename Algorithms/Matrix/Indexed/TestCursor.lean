import Algorithms.Matrix.Indexed.MarkSelected
import Algorithms.Matrix.Indexed.Identity

/-! Two synchronized streams of labels and capacities. A shared length
word at address zero supplies the stride of both streams. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Mark
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence
variable {n m w p q r a c z f : ℕ} {s : D}
    {rows : Fin m → Fin n} {labels : Fin n → Fin n} {cap : Vec n}
    {weights flags : Vec m} {K : ℝ}

structure Batch (n : ℕ) where
  keys : Fin n → Fin n
  values : Vec n

def Batch.ids (x : Batch n) := Levels.words x.keys
def Batch.caps (x : Batch n) := fields x.values

def Batch.restrict (rows : Fin m → Fin n) (x : Batch n) : Level m :=
  grouped (x.keys ∘ rows) (x.values ∘ rows)

structure Cursor (w lo : ℕ) (xs : List (Batch n)) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  stride : s.mem 0 = .inl n
  left : s.regs 23 = .inl xs.length
  fit : xs.length < 2^w
  data : ∃ r c, s.regs 20 = .inl r ∧ s.regs 21 = .inl c ∧ lo ≤ r ∧ lo ≤ c ∧
    r+xs.length*n < 2^w ∧ c+xs.length*n < 2^w ∧
    OutputsSlice s.mem r (xs.flatMap Batch.ids) ∧ OutputsSlice s.mem c (xs.flatMap Batch.caps)

def slide : Block :=
  .seq (.op (.load 3 0)) <| .seq (.op (.alu .wordAdd 20 ![20,3])) <|
  .seq (.op (.alu .wordAdd 21 ![21,3])) (.op (.alu .wordSub 23 ![23,1]))

theorem slide_spec {i : ℕ} (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (stride : s.mem 0 = .inl n) (left : s.regs 23 = .inl (i+1))
    (keys : s.regs 20 = .inl r) (vals : s.regs 21 = .inl c)
    (fit : i+1 < 2^w) (kr : r+n < 2^w) (cr : c+n < 2^w) :
    ∃ t, Exec w slide s t 4 ∧ t.regs 20 = .inl (r+n) ∧ t.regs 21 = .inl (c+n) ∧
      t.regs 23 = .inl i ∧ t.mem = s.mem := by
  have load := exec_read (dst := 3) zero stride (Nat.two_pow_pos w)
    (decide_eq_true (by omega : n < 2^w))
  exact ⟨_,thenDo 3 load <|
    thenDo 2 (exec_wordAdd (u := r) (v := n) (by exact keys) rfl kr) <|
    thenDo 1 (exec_wordAdd (u := c) (v := n) (by exact vals) rfl cr)
      (exec_wordSub (i := i+1) (j := 1) (by exact left) (by exact one) fit (by omega)),
    rfl,rfl,rfl,rfl⟩

end MatrixAlgorithms.Indexed.Mark

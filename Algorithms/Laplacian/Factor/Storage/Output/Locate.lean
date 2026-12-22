import Algorithms.Laplacian.Factor.Storage.Output.Send

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Operator
variable {w n z f B p : ℕ} {s t : D} {l : List (Edit n)} {d : Vec n}
variable {M : ℕ} {x : Arena (n+1) M}

def target : Block :=
  .seq (.op (.alu .wordMul 11 ![23,19])) <|
  .seq (.op (.alu .wordSub 7 ![20,23])) <| .seq (.op (.alu .wordSub 7 ![7,23])) <|
  .seq (.op (.alu .wordSub 7 ![7,11])) <| .seq (.op (.alu .wordSub 7 ![7,11])) <|
  .seq (.op (.alu .wordSub 7 ![7,23])) <|
  .seq (.op (.alu .wordSub 7 ![7,1])) <| .seq (.op (.alu .wordSub 7 ![7,1]))
    (.op (.copy 4 7))

theorem target_spec (h : Header x s) (off : x.tickets = p+1+1) (fit : x.high < 2^w) :
    ∃ t, Exec w target s t 9 ∧ t.regs 11 = .inl ((n+1)*M) ∧
      t.regs 7 = .inl p ∧ t.regs 4 = .inl p := by
  have eq := x.layout
  refine ⟨_,thenDo 8 (exec_wordMul h.dim h.size (by omega) (by omega) (by omega)) <|
    thenDo 7 (back (i := x.flags) (j := n+1) (by exact h.lengths) (by exact h.dim) (by omega)) <|
    thenDo 6 (back (i := x.pool) (j := n+1) rfl (by exact h.dim) (by omega)) <|
    thenDo 5 (back (i := x.v) (j := (n+1)*M) rfl rfl (by omega)) <|
    thenDo 4 (back (i := x.u) (j := (n+1)*M) rfl rfl (by omega)) <|
    thenDo 3 (back (i := x.tickets) (j := n+1) rfl (by exact h.dim) (by omega)) <|
    thenDo 2 (back (i := p+1) (j := 1) (by exact congrArg Sum.inl off) (by exact h.one) (by omega)) <|
    thenDo 1 (back (i := p) (j := 1) rfl (by exact h.one) (by omega))
      (exec_copy (n := p) rfl (by omega)),rfl,rfl,rfl⟩

def sources : Block :=
  .seq (.op (.alu .wordSub 8 ![22,21])) <|
  .seq (.op (.alu .wordAdd 8 ![22,8])) <| .seq (.op (.alu .wordAdd 8 ![8,19])) <|
  .seq (loadAt 2 12 8 19) <| .seq (.op (.alu .wordAdd 12 ![12,1])) <|
  .seq (.op (.alu .wordAdd 13 ![12,11])) <| .seq (.op (.alu .wordAdd 20 ![13,11])) <|
  .seq (.op (.alu .wordAdd 21 ![20,11])) (.op (.alu .wordSub 14 ![23,1]))

theorem sources_spec (h : Header x s) (capacity : s.regs 11 = .inl ((n+1)*M))
    (count : s.mem x.factor = .inl z) (cap : z ≤ (n+1)*M) (fit : x.high < 2^w) :
    let B := (n+1)*M
    ∃ t, Exec w sources s t 10 ∧ t.regs 2 = .inl z ∧ t.regs 14 = .inl n ∧
      t.regs 12 = .inl (dst x.factor) ∧ t.regs 13 = .inl (src x.factor B) ∧
      t.regs 20 = .inl (val x.factor B) ∧ t.regs 21 = .inl (piv x.factor B) := by
  let B := (n+1)*M
  have eq := x.layout
  have off : x.ends = values x.rows (n+1) B+(n+1)*B := rfl
  have bound : piv x.factor B < 2^w := by
    have : x.scratch = piv x.factor B+(n+1) := rfl
    omega
  have v : val x.factor B < 2^w := lt_of_le_of_lt (Nat.le_add_right _ B) bound
  have c : src x.factor B < 2^w := lt_of_le_of_lt (Nat.le_add_right _ B) v
  have r : dst x.factor < 2^w := lt_of_le_of_lt (Nat.le_add_right _ B) c
  have reach : values x.rows (n+1) B < 2^w := by omega
  refine ⟨_,thenDo 9 (exec_wordSub h.weights h.labels reach (by unfold values; omega)) <|
    thenDo 8 (exec_wordAdd (u := values x.rows (n+1) B) (v := (n+1)*B)
      (by exact h.weights) (by simp [Data.set,values,B]) (by omega)) <|
    thenDo 7 (exec_wordAdd (u := x.ends) (v := M) rfl (by exact h.size) (by omega)) <|
    thenDo 5 (exec_loadWordAt (a := x.wt) (i := M) (j := z) rfl
      (by exact h.size) (by omega) (by omega) count) <|
    thenDo 4 (exec_wordAdd (u := x.factor) (v := 1) rfl (by exact h.one) r) <|
    thenDo 3 (exec_wordAdd (u := dst x.factor) (v := B) rfl (by exact capacity) c) <|
    thenDo 2 (exec_wordAdd (u := src x.factor B) (v := B) rfl (by exact capacity) v) <|
    thenDo 1 (exec_wordAdd (u := val x.factor B) (v := B) rfl (by exact capacity) bound)
      (back (i := n) (j := 1) (by exact h.dim) (by exact h.one) (by omega)),
    rfl,rfl,rfl,rfl,rfl,rfl⟩

def measure : Block :=
  .seq (.op (.const 8 (.word 3))) <| .seq (.op (.alu .wordMul 16 ![8,2])) <|
  .seq (.op (.alu .wordAdd 16 ![16,14])) <| .seq (.op (.const 8 (.word 4)))
    (.op (.alu .wordAdd 16 ![16,8]))

theorem measure_spec (len : s.regs 2 = .inl z) (dim : s.regs 14 = .inl n)
    (fit : 3*z+n+4 < 2^w) :
    ∃ t, Exec w measure s t 5 ∧ t.regs 16 = .inl (3*z+n+4) := by
  exact ⟨_,thenDo 4 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 3 (exec_wordMul (i := 3) (j := z) rfl (by exact len) (by omega) (by omega) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := 3*z) (v := n) rfl (by exact dim) (by omega)) <|
    thenDo 1 (exec_word (by omega : 4 < 2^w)) (exec_wordAdd (u := 3*z+n) (v := 4) rfl rfl fit),rfl⟩

end
end GraphAlgorithms.Elim.Incidence.Machine

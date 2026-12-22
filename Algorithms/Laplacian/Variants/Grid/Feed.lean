import Algorithms.Laplacian.Variants.Grid.Layout

namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {M R d c l n w q : ℕ} {x : Arena (n+1) M} {s : D} {z : ℕ → Fin R} {k : Fin (n+1)}

/-- Advance the cursor by the live degree. Pass the old position in both
fraction columns to the existing bucket sampler. -/
def feed : Block :=
  .seq (.op (.alu .wordMul 11 ![23,19])) <|
  .seq (.op (.alu .wordSub 5 ![17,23])) <|
  .seq (.op (.alu .wordSub 5 ![5,11])) <|
  .seq (.op (.alu .wordSub 5 ![5,11])) <|
  .seq (.op (.alu .wordSub 9 ![5,1])) <|
  .seq (.op (.load 8 9)) <|
  .seq (.op (.alu .wordAdd 10 ![8,2])) <|
  .seq (storeAt 10 6 9 0) <|
  .seq (.op (.alu .wordAdd 5 ![5,8])) <|
  .seq (.op (.alu .wordAdd 17 ![5,11])) <|
  .seq (.op (.alu .wordAdd 4 ![15,19])) <|
  .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (.op (.alu .wordAdd 4 ![4,11])) <|
  .seq (.op (.alu .wordAdd 4 ![4,11])) <|
  .seq (.op (.alu .wordAdd 4 ![4,11])) <|
  .seq (.op (.alu .wordAdd 4 ![4,23])) (.op (.copy 18 14))

theorem feed_spec (h : Ready x k s) (size : s.regs 19 = .inl M) (rem : s.regs 14 = .inl q)
    (len : s.regs 2 = .inl l) (tape : Source x z d c s)
    (valid : c+l ≤ d) (hq : q ≤ n+1) (fit : x.high < 2^w) :
    ∃ t, Exec w feed s t 18 ∧ t.regs 5 = .inl (x.u+c) ∧
      t.regs 17 = .inl (x.v+c) ∧ t.regs 4 = .inl x.scratch ∧ t.regs 18 = .inl q ∧
      Header x t ∧ t.regs 2 = .inl l ∧ t.regs 15 = .inl x.wt ∧ t.regs 16 = .inl x.ends ∧
      Source x z d (c+l) t ∧ (∀ i, i ≠ cursor x → t.mem i = s.mem i) := by
  have eq := x.layout
  have lt := tape.cap
  have cur : cursor x + 1 = x.u := by unfold cursor; omega
  have pos : x.u+c+((n+1)*M) = x.v+c := by unfold Arena.v; omega
  have limit : x.scratch < 2^w := by omega
  have room : x.factor+1+(n+1)*M+(n+1)*M+(n+1)*M < 2^w := lt_of_le_of_lt (Nat.le_add_right _ (n+1)) limit
  have r₃ := lt_of_le_of_lt (Nat.le_add_right (x.factor+1+(n+1)*M+(n+1)*M) ((n+1)*M)) room
  have r₂ := lt_of_le_of_lt (Nat.le_add_right (x.factor+1+(n+1)*M) ((n+1)*M)) r₃
  have r₁ := lt_of_le_of_lt (Nat.le_add_right (x.factor+1) ((n+1)*M)) r₂
  have r₀ := lt_of_le_of_lt (Nat.le_add_right x.factor 1) r₁
  have small : q < 2^w := by omega
  refine ⟨_,thenDo 17 (exec_wordMul h.dim size (by omega) (by omega) (by omega)) <|
    thenDo 16 (back (i := x.pool) (j := (n+1)) (by exact h.mark) (by exact h.dim) (by omega)) <|
    thenDo 15 (back (i := x.v) (j := ((n+1)*M)) rfl rfl (by omega)) <|
    thenDo 14 (back (i := x.u) (j := ((n+1)*M)) rfl rfl (by omega)) <|
    thenDo 13 (back (i := cursor x) (j := 1) (by rw [cur]; rfl) (by exact h.one) (by omega)) <|
    thenDo 12 (exec_read (a := cursor x) (v := .inl c) rfl (by exact tape.pos)
      (by omega) (decide_eq_true (by omega : c < 2^w))) <|
    thenDo 11 (exec_wordAdd (u := c) (v := l) rfl (by exact len) (by omega)) <|
    thenDo 9 (exec_storeWordAt (a := cursor x) (i := 0) (j := c+l)
      rfl (by exact h.zero) (by omega) (by decide) rfl (by omega)) <|
    thenDo 8 (exec_wordAdd (u := x.u) (v := c) rfl rfl (by omega)) <|
    thenDo 7 (exec_wordAdd (u := x.u+c) (v := ((n+1)*M)) rfl rfl (by omega)) <|
    thenDo 6 (exec_wordAdd (u := x.wt) (v := M) (by exact h.weight) (by exact size) r₀) <|
    thenDo 5 (exec_wordAdd (u := x.factor) (v := 1) rfl (by exact h.one) r₁) <|
    thenDo 4 (exec_wordAdd (u := x.factor+1) (v := (n+1)*M) rfl rfl r₂) <|
    thenDo 3 (exec_wordAdd (u := x.factor+1+(n+1)*M) (v := (n+1)*M) rfl rfl r₃) <|
    thenDo 2 (exec_wordAdd (u := x.factor+1+(n+1)*M+(n+1)*M) (v := (n+1)*M) rfl rfl room) <|
    thenDo 1 (exec_wordAdd (u := piv x.factor ((n+1)*M)) (v := (n+1)) rfl (by exact h.dim) limit)
      (exec_copy (n := q) (by exact rem) small),rfl,congrArg Sum.inl pos,rfl,rfl,
      ⟨⟨h.one,h.lengths,h.labels,h.weights,h.dim⟩,h.zero,size⟩,len,h.weight,h.lab,?_,?_⟩
  · apply tape.move
    · exact Function.update_self _ _ _
    exact fun _ _ hi => Function.update_of_ne hi _ _
  exact fun _ hi => Function.update_of_ne hi _ _

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

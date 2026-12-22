import Algorithms.Laplacian.Factor.Storage.Step.Read

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {N M w n q : ℕ} {s t : D} {x : Arena N M} {a : Store N} {k : Fin N}
  {V dead : Finset (Fin N)} {H : Bag N} {supply : Supply N M} {v : Fin q → Fin N}

def mark : Block := storeAt 1 10 17 18

theorem mark_spec (h : Reader N (N*M) x.rows x.flags x.ends x.wt k s) (flags : Marked dead x.flags s) (fit : x.high < 2^w) :
    ∃ t, Exec w mark s t 2 ∧ Marked (insert k dead) x.flags t ∧
      Frame (M := real) {10} {x.flags+k.val} s t := by
  have eq := x.layout
  refine ⟨_,exec_storeWordAt h.mark h.pivot (by omega) (by decide) h.one (by omega),?_,?_,?_⟩
  · intro j
    by_cases e : j = k
    · simp [Data.set,Data.write,e]
    have ne : j.val ≠ k.val := fun hj => e (Fin.ext hj)
    simp [Data.set,Data.write,e,ne,flags j]
  · exact fun _ hi => Function.update_of_ne hi _ _
  exact fun _ hi => Function.update_of_ne hi _ _

/-- Locate the two contiguous ticket rows of the selected vertex, and the
scratch space beyond the pivot vector. Save the remaining pool size in 18. -/
def feed : Block :=
  .seq (.op (.alu .wordMul 11 ![23,19])) <|
  .seq (.op (.alu .wordSub 5 ![17,23])) <|
  .seq (.op (.alu .wordSub 5 ![5,11])) <|
  .seq (.op (.alu .wordSub 5 ![5,11])) <|
  .seq (.op (.alu .wordMul 8 ![18,19])) <|
  .seq (.op (.alu .wordAdd 5 ![5,8])) <|
  .seq (.op (.alu .wordAdd 17 ![5,11])) <|
  .seq (.op (.alu .wordAdd 4 ![15,19])) <|
  .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (.op (.alu .wordAdd 4 ![4,11])) <|
  .seq (.op (.alu .wordAdd 4 ![4,11])) <|
  .seq (.op (.alu .wordAdd 4 ![4,11])) <|
  .seq (.op (.alu .wordAdd 4 ![4,23])) (.op (.copy 18 14))

theorem feed_spec (h : Reader N (N*M) x.rows x.flags x.ends x.wt k s) (size : s.regs 19 = .inl M) (left : s.regs 14 = .inl q)
    (hq : q ≤ N) (fit : x.high < 2^w) :
    ∃ t, Exec w feed s t 14 ∧ t.regs 5 = .inl (x.u+k.val*M) ∧
      t.regs 17 = .inl (x.v+k.val*M) ∧ t.regs 4 = .inl x.scratch ∧ t.regs 18 = .inl q := by
  have eq := x.layout
  have lt := ticket_bound k M
  have pos : x.u+k.val*M+(N*M) = x.v+k.val*M := by unfold Arena.v; omega
  have limit : x.scratch < 2^w := by omega
  have room : x.factor+1+N*M+N*M+N*M < 2^w := lt_of_le_of_lt (Nat.le_add_right _ N) limit
  have r₃ := lt_of_le_of_lt (Nat.le_add_right (x.factor+1+N*M+N*M) (N*M)) room
  have r₂ := lt_of_le_of_lt (Nat.le_add_right (x.factor+1+N*M) (N*M)) r₃
  have r₁ := lt_of_le_of_lt (Nat.le_add_right (x.factor+1) (N*M)) r₂
  have r₀ := lt_of_le_of_lt (Nat.le_add_right x.factor 1) r₁
  have rem : q < 2^w := by omega
  refine ⟨_,thenDo 13 (exec_wordMul h.dim size (by omega) (by omega) (by omega)) <|
    thenDo 12 (back (i := x.pool) (j := N) (by exact h.mark) (by exact h.dim) (by omega)) <|
    thenDo 11 (back (i := x.v) (j := (N*M)) rfl rfl (by omega)) <|
    thenDo 10 (back (i := x.u) (j := (N*M)) rfl rfl (by omega)) <|
    thenDo 9 (exec_wordMul (i := k.val) (j := M) (by exact h.pivot) (by exact size)
      (by omega) (by omega) (by omega)) <|
    thenDo 8 (exec_wordAdd (u := x.u) (v := k.val*M) rfl rfl (by omega)) <|
    thenDo 7 (exec_wordAdd (u := x.u+k.val*M) (v := (N*M)) rfl rfl (by omega)) <|
    thenDo 6 (exec_wordAdd (u := x.wt) (v := M) (by exact h.weight) (by exact size) r₀) <|
    thenDo 5 (exec_wordAdd (u := x.factor) (v := 1) rfl (by exact h.one) r₁) <|
    thenDo 4 (exec_wordAdd (u := x.factor+1) (v := N*M) rfl rfl r₂) <|
    thenDo 3 (exec_wordAdd (u := x.factor+1+N*M) (v := N*M) rfl rfl r₃) <|
    thenDo 2 (exec_wordAdd (u := x.factor+1+N*M+N*M) (v := N*M) rfl rfl room) <|
    thenDo 1 (exec_wordAdd (u := piv x.factor (N*M)) (v := N) rfl (by exact h.dim) limit)
      (exec_copy (n := q) (by exact left) rem),rfl,?_,rfl,rfl⟩
  exact congrArg Sum.inl pos

end
end GraphAlgorithms.Elim.Incidence.Machine

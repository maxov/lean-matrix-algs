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

/-- Mark the pivot and keep the row reader and loop counters live. -/
theorem mark_ready {d : ℕ} (h : Reader N (N*M) x.rows x.flags x.ends x.wt k s)
    (size : s.regs 19 = .inl M) (left : s.regs 14 = .inl q) (len : s.regs 2 = .inl d)
    (flags : Marked dead x.flags s) (fit : x.high < 2^w) :
    ∃ u, Exec w mark s u 2 ∧ Marked (insert k dead) x.flags u ∧
      Reader N (N*M) x.rows x.flags x.ends x.wt k u ∧
      u.regs 19 = .inl M ∧ u.regs 14 = .inl q ∧ u.regs 2 = .inl d ∧
      ∀ j, j ≠ x.flags+k.val → u.mem j = s.mem j := by
  obtain ⟨u,m,fl,f⟩ := mark_spec h flags fit
  exact ⟨_,m,fl,h.keep (fun i hi => f.reg i
    ((show ∀ j : Reg, Fixed j → j ∉ ({10} : Set Reg) by decide) i hi)),
    (f.reg 19 (by decide)).trans size,(f.reg 14 (by decide)).trans left,
    (f.reg 2 (by decide)).trans len,f.mem⟩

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

/-- Both array-backed samplers use the same ticket rows, even when
one of them also reads high digits. The sequential source has its own feed. -/
theorem ticket_rows {l : ℕ} (h : Reader N (N*M) x.rows x.flags x.ends x.wt k s)
    (size : s.regs 19 = .inl M) (left : s.regs 14 = .inl q) (len : s.regs 2 = .inl l)
    (flags : Marked dead x.flags s) (hq : q ≤ N) (fit : x.high < 2^w) :
    ∃ u d, Exec w mark s u 2 ∧ Exec w feed u d 14 ∧
      d.regs 5 = .inl (x.u+k.val*M) ∧ d.regs 17 = .inl (x.v+k.val*M) ∧
      d.regs 4 = .inl x.scratch ∧ d.regs 18 = .inl q ∧ Header x d ∧
      d.regs 2 = .inl l ∧ d.regs 15 = .inl x.wt ∧ d.regs 16 = .inl x.ends ∧
      Marked (insert k dead) x.flags d ∧ ∀ j, j ≠ x.flags+k.val → d.mem j = s.mem j := by
  obtain ⟨u,m,fl,reader,sz,num,degree,keep⟩ := mark_ready h size left len flags fit
  obtain ⟨d,r,first,second,dst,qleft⟩ := feed_spec reader sz num hq fit
  have fr := Frame.scratch r.within {i | 4 ≤ i.val ∧ i.val ≤ 11 ∨ i = 17 ∨ i = 18} (by decide)
  have old : Header x u := ⟨reader.toPointers,reader.zero,sz⟩
  refine ⟨u,d,m,r,first,second,dst,qleft,old.keep ?_,(fr.reg 2 (by decide)).trans degree,
    (fr.reg 15 (by decide)).trans reader.weight,(fr.reg 16 (by decide)).trans reader.lab,
    fun j => (congrFun fr.mem_eq _).trans (fl j),fun j hj => (congrFun fr.mem_eq j).trans (keep j hj)⟩
  exact fun i hi => fr.reg i ((show ∀ j : Reg, HighReg j →
    j ∉ {i : Reg | 4 ≤ i.val ∧ i.val ≤ 11 ∨ i = 17 ∨ i = 18} by decide) i hi)

end
end GraphAlgorithms.Elim.Incidence.Machine

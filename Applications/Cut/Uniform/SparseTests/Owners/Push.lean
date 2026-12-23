import Applications.Cut.Uniform.SparseTests.Owners.Setup

namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m q k w b : ℕ} {s t : D} {src dst : Fin m → Fin n}
    {f : Fin k → Fin n → Option (Fin q)}

variable {l : Pairs m q} {e : Fin m}

structure Stored (n k : ℕ) (l : Pairs m q) (s : D) : Prop where
  count : s.regs 16 = .inl l.length
  rows : Indices s (start n m k+1) (ids l)
  cols : Indices s (columns n m k) (keys l)

theorem Stored.keep (h : Stored n k l s) (cnt : t.regs 16 = s.regs 16) (mem : t.mem = s.mem) :
    Stored n k l t := ⟨cnt.trans h.count,fun i => (congrFun mem _).trans (h.rows i),
      fun i => (congrFun mem _).trans (h.cols i)⟩

abbrev Fixed (i : Reg) := i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 16

def push : Block := .seq (storeAt 11 10 12 16) <| .seq (storeAt 15 10 13 16)
  (.op (.alu .wordAdd 16 ![16,1]))

theorem push_spec (h : Slots n m k q s) (old : Stored n k l s) (j : Fin m ⊕ Fin q)
    (row : s.regs 11 = .inl (finSumFinEquiv j).val) (edge : s.regs 15 = .inl e.val)
    (cap : l.length < capacity m k) (space : Space n m k q w) :
    ∃ t, Exec w push s t 5 ∧ Stored n k (l++[(j,e)]) t ∧
      (∀ i, Fixed i → t.regs i = s.regs i) ∧ (∀ i, i < start n m k ∨ limit n m k ≤ i → t.mem i = s.mem i) := by
  let a := start n m k+1
  let b := columns n m k
  have bound := space.tests
  have stop : b+capacity m k < 2^w := space.room
  have sep : b = a+capacity m k+1 := rfl
  have wide := (finSumFinEquiv j).isLt.trans bound
  have left := exec_storeWordAt (src := 11) (tmp := 10) h.row old.count
    (by change a+l.length < 2^w; omega : start n m k+1+l.length < 2^w) (by decide) row wide
  let d := (s.set 10 (.inl (a+l.length))).write (a+l.length) (.inl (finSumFinEquiv j).val)
  have right := exec_storeWordAt (s := d) (base := 13) (index := 16) (tmp := 10)
    (src := 15) (a := b) (i := l.length) (j := e.val) h.col old.count
    (by omega : b+l.length < 2^w) (by decide) edge (by omega)
  let u := (d.set 10 (.inl (b+l.length))).write (b+l.length) (.inl e.val)
  have next := exec_wordAdd (x := u) (dst := 16) (a := 16) (b := 1)
    (u := l.length) (v := 1) old.count h.one (by omega : l.length+1 < 2^w)
  refine ⟨_,left.seq (right.seq next),⟨by simp [Data.set],?_,?_⟩,?_,?_⟩
  · intro i
    obtain ⟨i,hi⟩ := i
    simp only [List.length_append,List.length_singleton] at hi
    by_cases prev : i < l.length
    · have z := old.rows ⟨i,prev⟩
      simp only [ids,Function.comp_apply,List.get_eq_getElem] at z
      change u.mem (a+i) = _
      simp [u,d,Data.write,Data.set,Function.update_apply,ids,prev]
      split_ifs <;> omega
    · have eq : i = l.length := by omega
      subst i
      change u.mem (a+l.length) = _
      simp [u,d,Data.write,Data.set,show a ≠ b by omega,ids]
  · intro i
    obtain ⟨i,hi⟩ := i
    simp only [List.length_append,List.length_singleton] at hi
    by_cases prev : i < l.length
    · have z := old.cols ⟨i,prev⟩
      simp only [keys,Function.comp_apply,List.get_eq_getElem] at z
      change u.mem (b+i) = _
      simp [u,d,Data.write,Data.set,Function.update_apply,keys,prev]
      split_ifs <;> omega
    · have eq : i = l.length := by omega
      subst i
      change u.mem (b+l.length) = _
      simp [u,Data.write,keys]
  · intro i hi
    simp [u,d,Data.set,Data.write,hi.1,hi.2.2]
  · intro i hi
    have ha : a = start n m k+1 := rfl
    have hb : limit n m k = b+capacity m k := rfl
    simp [u,d,Data.set,Data.write,show i ≠ a+l.length by omega,show i ≠ b+l.length by omega]

end
end UniformCut.SparseTests.Owners

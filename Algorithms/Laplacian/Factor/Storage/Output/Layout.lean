import Algorithms.Laplacian.Factor.Storage.Output.Table

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w f B r c : ℕ} {k : Fin n} {a : Store (n+1)} {s d t : D} {l : List (Edit n)}


variable {M : ℕ}

structure Table (f B : ℕ) (l : List (Edit n)) (s : D) : Prop where
  count : s.mem f = .inl l.length
  data : Edits f B l s

def locate : Block :=
  .seq (.op (.alu .wordMul 11 ![23,19])) <| .seq (loadAt 8 4 15 19) <|
  .seq (.op (.alu .wordAdd 4 ![4,1])) <| .seq (.op (.alu .wordAdd 5 ![4,11])) <|
  .seq (.op (.alu .wordAdd 6 ![5,11])) (.op (.alu .wordSub 12 ![18,1]))

def save : Block :=
  .seq (.op (.alu .wordAdd 13 ![6,11])) <|
  .seq (.op (.alu .add 10 ![7,7])) <|
  .seq (storeAt 10 9 13 12) (storeAt 8 9 15 19)

def output : Block := .seq locate (.seq emitAll save)

abbrev Unchanged (i : Reg) := i.val < 3 ∨ 14 ≤ i.val

theorem locate_spec (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (dim : s.regs 23 = .inl (n+1)) (size : s.regs 19 = .inl M)
    (lab : s.regs 16 = .inl r) (wt : s.regs 15 = .inl c)
    (chosen : s.regs 18 = .inl k.succ.val) (buf : Buffer k.succ r c (star a.edges k.succ) s)
    (fresh : a.diag k.succ = 0) (tab : Table (c+M) B l s) (cap : l.length ≤ B)
    (eq : B = (n+1)*M) (fit : piv (c+M) B+(n+1) < 2^w) :
    ∃ t, Exec w locate s t 7 ∧ Column a k r c (c+M) B t ∧
      t.regs 8 = .inl l.length ∧ t.regs 11 = .inl B := by
  have pos : 0 < degree a.edges k.succ → 0 < a.pivot k.succ := by
    rw [Store.pivot,fresh,zero_add]
    exact fun h => CliqueSample.total_pos _ h (weights_pos _ _)
  have sum : s.regs 7 = .inr (a.pivot k.succ) := by
    rw [Store.pivot,fresh,zero_add]
    exact buf.total_eq
  subst B
  unfold piv val src dst at fit
  refine ⟨_,thenDo 6 (exec_wordMul dim size (by omega) (by omega) (by omega)) <|
    thenDo 4 (exec_loadWordAt (a := c) (i := M) (j := l.length) (by exact wt)
      (by exact size) (by omega) (by omega) tab.count) <|
    thenDo 3 (exec_wordAdd (u := c+M) (v := 1) rfl (by exact one) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := c+M+1) (v := (n+1)*M) rfl rfl (by omega)) <|
    thenDo 1 (exec_wordAdd (u := c+M+1+(n+1)*M) (v := (n+1)*M) rfl rfl (by omega))
      (exec_wordSub (i := k.succ.val) (j := 1) (by exact chosen) (by exact one)
        (by simp; omega) (by simp)),⟨zero,one,buf.len,rfl,rfl,rfl,sum,rfl,wt,lab,buf.ends,
          buf.weights,pos⟩,rfl,rfl⟩

theorem save_spec (h : Column a k r c (c+M) B s) (size : s.regs 19 = .inl M)
    (cap : l.length ≤ B) (count : s.regs 8 = .inl l.length)
    (space : s.regs 11 = .inl B) (data : Edits (c+M) B l s)
    (fit : piv (c+M) B+(n+1) < 2^w) :
    ∃ t, Exec w save s t 6 ∧ Table (c+M) B l t ∧
      (∀ i : Fin n, t.mem (piv (c+M) B+i.val) =
        if i = k then .inr (2*a.pivot k.succ) else s.mem (piv (c+M) B+i.val)) ∧
      (∀ i, Unchanged i → t.regs i = s.regs i) ∧ Outside s t (c+M) (1+3*B+n) := by
  have e : piv (c+M) B = c+M+1+B+B+B := rfl
  have v : val (c+M) B = c+M+1+B+B := rfl
  refine ⟨_,thenDo 5 (exec_wordAdd h.values space (by omega)) <|
    thenDo 4 (exec_add (x := a.pivot k.succ) (y := a.pivot k.succ)
      (by exact h.total) (by exact h.total)) <|
    thenDo 2 (exec_storeFieldAt (a := piv (c+M) B) (i := k.val) (x := a.pivot k.succ+a.pivot k.succ)
      rfl (by exact h.index) (by omega) (by decide) rfl)
      (exec_storeWordAt (a := c) (i := M) (j := l.length)
        (by exact h.wt) (by exact size) (by omega) (by decide) (by exact count) (by omega)),
    ⟨by simp [Data.write],?_⟩,?_,?_,?_⟩
  · have same (j : ℕ) (lo : c+M < j) (hi : j < piv (c+M) B) :
        (Function.update (Function.update s.mem (piv (c+M) B+k.val)
        (.inr (a.pivot k.succ+a.pivot k.succ))) (c+M) (.inl l.length)) j = s.mem j := by
      simp [lo.ne',show j ≠ piv (c+M) B+k.val by omega]
    exact ⟨fun i => (same _ (by unfold dst; omega) (by unfold dst; omega)).trans (data.row i),
      fun i => (same _ (by unfold src dst; omega) (by unfold src dst; omega)).trans (data.col i),
      fun i => (same _ (by omega) (by omega)).trans (data.weight i)⟩
  · intro i
    by_cases eq : i = k
    · simp [Data.set,Data.write,eq,show piv (c+M) B+k.val ≠ c+M by omega,two_mul]
    simp [Data.set,Data.write,eq,show piv (c+M) B+i.val ≠ c+M by omega,
      show i.val ≠ k.val from fun h => eq (Fin.ext h)]
  · intro i hi
    obtain ⟨ne₁,ne₂,ne₃⟩ := (show ∀ i : Reg, Unchanged i → i ≠ 9 ∧ i ≠ 10 ∧ i ≠ 13 by decide) i hi
    simp [Data.set,Data.write,ne₁,ne₂,ne₃]
  intro i hi
  simp [Data.set,Data.write,show i ≠ c+M by omega,show i ≠ piv (c+M) B+k.val by omega]

end
end GraphAlgorithms.Elim.Incidence.Machine

import Algorithms.Laplacian.Factor.Storage.Rows.Scatter

/-! Stale records are read and tested, but do not enter the star or its
weight sum. Registers 16 and 15 hold the label and weight destinations. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {N B p q r c w : ℕ} {s d : D} {H L : Bag N} {k : Fin N}
    {dead : Finset (Fin N)} {e : Edge N}

def Marked (dead : Finset (Fin N)) (q : ℕ) (s : D) :=
  ∀ i : Fin N, s.mem (q+i.val) = .inl (if i ∈ dead then 1 else 0)

structure Buffer (k : Fin N) (r c : ℕ) (L : Bag N) (s : D) : Prop where
  len : s.regs 2 = .inl L.length
  total : s.regs 7 = .inr (L.map Edge.w).sum
  cells : ∀ i (hi : i < L.length), s.mem (r+i) = .inl (other k L[i]).val ∧
    s.mem (c+i) = .inr L[i].w

theorem Buffer.total_eq (h : Buffer k r c (star H k) s) :
    s.regs 7 = .inr (CliqueSample.total (weights H k)) := by
  rw [h.total,← Fin.sum_univ_fun_getElem]
  rfl

theorem Buffer.weights (h : Buffer k r c (star H k) s) :
    Holds s c (Elim.weights H k) := fun i => (h.cells _ i.isLt).2

theorem Buffer.ends (h : Buffer k r c (star H k) s) :
    Indices s r (endpoint H k) := fun i => (h.cells _ i.isLt).1

def accept : Block :=
  .seq (loadAt 10 11 22 8) <|
  .seq (storeAt 9 11 16 2) <| .seq (storeAt 10 11 15 2) <|
  .seq (.op (.alu .add 7 ![7,10])) (.op (.alu .wordAdd 2 ![2,1]))

abbrev Safe (i : Reg) := i.val < 2 ∨ (3 ≤ i.val ∧ i.val ≤ 6) ∨ 12 ≤ i.val

theorem accept_spec {i : ℕ} (ptr : Pointers N B p s) (buf : Buffer k r c L s)
    (lab : s.regs 16 = .inl r) (wt : s.regs 15 = .inl c)
    (pos : s.regs 8 = .inl (addr k i)) (otherEnd : s.regs 9 = .inl (other k e).val)
    (cell : s.mem (values p N B+addr k i) = .inr e.w)
    (lt : i < B) (sep : stop p N B ≤ r) (space : r+L.length < c) (fit : c+L.length < 2^w) :
    ∃ t, Exec w accept s t 8 ∧ Buffer k r c (L++[e]) t ∧
      (∀ j, Safe j → t.regs j = s.regs j) ∧
      (∀ a, a ≠ r+L.length → a ≠ c+L.length → t.mem a = s.mem a) := by
  have idx := below k lt
  have low : values p N B+addr k i < stop p N B := by unfold stop; omega
  have wide : N < r := by unfold stop values ids at *; omega
  have es := (other k e).isLt
  refine ⟨_,thenDo 6 (exec_loadFieldAt ptr.weights pos (by omega) cell) <|
    thenDo 4 (exec_storeWordAt (a := r) (i := L.length) (j := (other k e).val)
      (by exact lab) (by exact buf.len) (by omega) (by decide) (by exact otherEnd) (by omega)) <|
    thenDo 2 (exec_storeFieldAt (a := c) (i := L.length) (x := e.w)
      (by exact wt) (by exact buf.len) fit (by decide) rfl) <|
    thenDo 1 (exec_add (x := (L.map Edge.w).sum) (y := e.w) (by exact buf.total) rfl)
      (exec_wordAdd (u := L.length) (v := 1) (by exact buf.len) (by exact ptr.one) (by omega)),
    ⟨?_,?_,?_⟩,?_,?_⟩
  · rw [List.length_append,List.length_singleton]; rfl
  · rw [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]; rfl
  · intro j hj
    simp only [List.length_append,List.length_singleton] at hj
    by_cases h : j < L.length
    · obtain ⟨a,b⟩ := buf.cells j h
      simp only [Data.set,Data.write,Function.update_apply,List.getElem_append_left h]
      split_ifs <;> first | omega | exact ⟨a,b⟩
    have eq : j = L.length := by omega
    subst j
    simp [Data.set,Data.write,show r ≠ c by omega]
  · intro j hj
    have fact : ∀ j : Reg, Safe j → j ≠ 2 ∧ j ≠ 7 ∧ j ≠ 10 ∧ j ≠ 11 := by decide
    obtain ⟨n₂,n₇,n₁₀,n₁₁⟩ := fact j hj
    simp [Data.set,Data.write,n₂,n₇,n₁₀,n₁₁]
  intro j a b
  simp [Data.set,Data.write,a,b]

end
end GraphAlgorithms.Elim.Incidence.Machine

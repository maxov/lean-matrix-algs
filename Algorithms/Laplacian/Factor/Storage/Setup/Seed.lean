import Algorithms.Laplacian.Factor.Storage.Step.Loop

/-! Initialize just the pool, the deleted flags, the row lengths and the edit
count. None of the empty capacity is traversed. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {w n m M r N p : ℕ} {s t : D} {x : Arena (n+1) M} {H : Bag (n+1)}
  {G : Graph n m} {d : Vec n} {supply : Supply (n+1) M}

def clearRows : Block := Kernel.update (.op (.const 8 (.word 0)))

theorem clearRows_spec (h : Bounds s (N+N)) (base : s.regs 4 = .inl p)
    (fit : p+N+N < 2^w) :
    ∃ t, Exec w clearRows s t (1+((N+N)*6+2)) ∧ Keep s t ∧
      Marked (N := N) ∅ p t ∧ (∀ i : Fin N, t.mem (p+N+i.val) = .inl 0) ∧
      Outside s t p (N+N) := by
  have run : ∃ t, Exec w clearRows s t (1+((N+N)*6+2)) ∧
      Writes w clearRows s p (N+N) ∧ (∀ i : Fin (N+N), t.mem (p+i.val) = .inl 0) ∧
      Keep s t ∧ Outside s t p (N+N) := by
    apply updateCells_spec (z := fun _ => .inl 0) (b := 1)
      (fun _ => decide_eq_true (Nat.two_pow_pos w)) h base (by omega) (by omega) rfl
    intro i u z
    refine ⟨_,exec_word (Nat.two_pow_pos w),rfl,z.idx,?_,rfl⟩
    exact fun j hj => Function.update_of_ne (protected_ne hj).2.1 _ _
  obtain ⟨t,r,_,data,keep,mem⟩ := run
  refine ⟨_,r,keep,fun i => ?_,fun i => ?_,mem⟩
  · simpa using data (i.castAdd N)
  rw [add_assoc]
  exact data (Fin.natAdd N i)

def label : Block := Kernel.update (.op (.alu .wordAdd 8 ![3,1]))

theorem label_spec (h : Bounds s n) (base : s.regs 4 = .inl p) (fit : p+n < 2^w) :
    ∃ t, Exec w label s t (1+(n*6+2)) ∧ Keep s t ∧
      Pool.Machine.Stored (Elim.active n) Fin.succ p t ∧ Outside s t p n := by
  have run : ∃ t, Exec w label s t (1+(n*6+2)) ∧
      Writes w label s p n ∧ (∀ j : Fin n, t.mem (p+j.val) = .inl j.succ.val) ∧
      Keep s t ∧ Outside s t p n := by
    apply updateCells_spec (z := fun j : Fin n => .inl j.succ.val) (b := 1)
      (fun j => decide_eq_true (by simp; omega : j.succ.val < 2^w)) h base (by omega) (by omega) rfl
    intro i u z
    refine ⟨_,exec_wordAdd z.idx ((z.keep 1 (by decide)).trans h.one) (by omega),rfl,z.idx,?_,rfl⟩
    exact fun j hj => Function.update_of_ne (protected_ne hj).2.1 _ _
  obtain ⟨t,r,_,data,keep,mem⟩ := run
  exact ⟨_,r,keep,⟨(keep 1 (by decide)).trans h.one,(keep 2 (by decide)).trans h.len,
    (keep 4 (by decide)).trans base,data,Fin.succ_injective n,fun k => by simp [Elim.active]⟩,mem⟩

def reset : Block :=
  .seq (.op (.alu .wordSub 2 ![23,1])) <|
  .seq (.op (.alu .wordSub 4 ![20,23])) <| .seq (.op (.alu .wordSub 4 ![4,23])) <|
  .seq (.op (.alu .wordSub 8 ![22,21])) <| .seq (.op (.alu .wordAdd 8 ![22,8])) <|
  .seq (.op (.alu .wordAdd 8 ![8,19])) (storeAt 0 10 8 19)

theorem reset_spec (h : Header x s) (fit : x.high < 2^w) :
    ∃ t, Exec w reset s t 8 ∧ t.regs 2 = .inl n ∧ t.regs 4 = .inl x.pool ∧
      t.mem x.factor = .inl 0 ∧ Header x t ∧ (∀ j, j ≠ x.factor → t.mem j = s.mem j) := by
  have eq := x.layout
  have off : x.ends = values x.rows (n+1) ((n+1)*M)+(n+1)*((n+1)*M) := rfl
  refine ⟨_,thenDo 7 (back (i := n) (j := 1) h.dim h.one (by omega)) <|
    thenDo 6 (back (i := x.flags) (j := n+1) (by exact h.lengths) (by exact h.dim) (by omega)) <|
    thenDo 5 (back (i := x.pool) (j := n+1) rfl (by exact h.dim) (by omega)) <|
    thenDo 4 (exec_wordSub (i := values x.rows (n+1) ((n+1)*M)) (j := ids x.rows (n+1))
      (by exact h.weights) (by exact h.labels) (by omega) (by unfold values; omega)) <|
    thenDo 3 (exec_wordAdd (u := values x.rows (n+1) ((n+1)*M)) (v := (n+1)*((n+1)*M))
      (by exact h.weights) (by simp [Data.set,values]) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := x.ends) (v := M) rfl (by exact h.size) (by omega))
      (exec_storeWordAt (a := x.wt) (i := M) (j := 0) rfl (by exact h.size) (by omega)
        (by decide) (by exact h.zero) (Nat.two_pow_pos w)),rfl,rfl,?_,
    ⟨⟨h.one,h.lengths,h.labels,h.weights,h.dim⟩,h.zero,h.size⟩,fun j hj => Function.update_of_ne hj _ _⟩
  exact Function.update_self _ _ _

end
end GraphAlgorithms.Elim.Incidence.Machine

import Applications.Cut.Nonuniform.Gram.Reciprocal

/-! Each pivot prepends a complete block to the factor. Register 8
moves down the stack and register 9 counts the columns already emitted. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def reserve : Block :=
  .seq (.op (.alu .wordSub 10 ![13,7])) <| .seq (.op (.alu .wordAdd 9 ![9,10])) <|
  .seq (.op (.alu .wordMul 11 ![10,2])) (.op (.alu .wordSub 8 ![8,11]))

theorem reserve_spec (h : Header s n i) (ptr : s.regs 8 = .inl p)
    (used : s.regs 9 = .inl j) (last : s.regs 13 = .inl (scratch n+m))
    (room : scratch n+m < 2^w) (fit : p < 2^w) (space : m*n ≤ p) (cnt : j+m < 2^w) :
    ∃ a, Exec w reserve s a 4 ∧ a.regs 8 = .inl (p-m*n) ∧ a.regs 9 = .inl (j+m) ∧
      a.regs 11 = .inl (m*n) ∧ Frame {8,9,10,11} ∅ s a := by
  have start := exec_wordSub (dst := 10) last h.buf room (by omega)
  rw [Nat.add_sub_cancel_left] at start
  have hn : n < 2^w := by unfold scratch at room; omega
  have mid := exec_wordAdd (x := s.set 10 (.inl m)) (dst := 9) (a := 9) (b := 10)
    (u := j) (v := m) used rfl cnt
  have run : ∃ a, Exec w reserve s a 4 ∧ a.regs 8 = .inl (p-m*n) ∧
      a.regs 9 = .inl (j+m) ∧ a.regs 11 = .inl (m*n) :=
    ⟨_,start.seq <| mid.seq <| thenDo 1 (exec_wordMul (i := m) (j := n)
      rfl (by exact h.dim) (by omega) hn (by omega))
      (exec_wordSub (i := p) (j := m*n) (by exact ptr) rfl fit space),rfl,rfl,rfl⟩
  obtain ⟨a,run,ptr,count,len⟩ := run
  exact ⟨a,run,ptr,count,len,Frame.scratch run.within _ (by decide)⟩

theorem frozen {c : Block} (run : ExecWithin w c s a t)
    (check : c.ops.all (fun o => (Frame.destination o).all fun r => decide (8 ≤ r)))
    (h : Header s n i) : Header a n i := by
  apply h.keep
  intro r hr
  apply Frame.reg_of_untouched run
  intro o ho bad
  have eq := List.all_eq_true.mp check o ho
  rw [bad] at eq
  exact (not_le_of_gt hr) (of_decide_eq_true eq)

end SC.GramRAM

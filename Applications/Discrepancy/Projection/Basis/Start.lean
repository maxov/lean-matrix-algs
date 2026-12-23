import Applications.Discrepancy.Projection.Basis.Loop

/-! Row selection as a callable block. The accepted matrix stays in
the array immediately after the mask, ready for the weighted projector. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}

def init : Prog :=
  .seq (.op (.const 25 (.word 1))) <| .seq (.op (.alu .wordAdd 29 ![24,25])) <|
  .seq (.op (.alu .wordAdd 30 ![29,26])) <| .seq (.op (.const 31 (.word 3))) <|
  .seq (.op (.alu .wordAdd 30 ![30,31])) <| .seq (.op (.const 31 (.word 0))) <|
  .seq (.op (.copy 32 30)) <| .seq (.op (.alu .wordMul 33 ![26,27])) <|
  .seq (.op (.alu .wordAdd 33 ![30,33])) (.op (.const 34 (.word 0)))

def choose : Prog := .seq init loop

structure Args (s : X) (p b n d : ℕ) : Prop where
  base : s.regs 24 = .inl b
  rows : s.regs 26 = .inl n
  cols : s.regs 27 = .inl d
  src : s.regs 28 = .inl p

theorem init_spec (l : Layout w p b n d) (h : Args s p b n d) :
    ∃ t, Exec w init s t 10 ∧ Header t p b n d ∧ Cursor t b n d 0 0 ∧ t.mem = s.mem := by
  have fit := l.fit
  unfold workBase start at fit
  refine ⟨_,thenDo 9 (exec_word (by omega : 1 < 2^w)) <|
    thenDo 8 (exec_wordAdd (u := b) (v := 1) (by exact h.base) rfl (by omega)) <|
    thenDo 7 (exec_wordAdd (u := b+1) (v := n) rfl (by exact h.rows) (by omega)) <|
    thenDo 6 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 5 (exec_wordAdd (u := b+1+n) (v := 3) rfl rfl (by omega)) <|
    thenDo 4 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 3 (exec_copy (n := start b n) rfl (by unfold start; omega)) <|
    thenDo 2 (exec_wordMul (i := n) (j := d) (by exact h.rows) (by exact h.cols)
      l.rows l.cols (by omega)) <|
    thenDo 1 (exec_wordAdd (u := start b n) (v := n*d) rfl rfl l.fit)
      (exec_word (Nat.two_pow_pos w)),
    ⟨h.base,rfl,h.rows,h.cols,h.src,rfl,rfl,rfl⟩,⟨rfl,?_,rfl⟩,rfl⟩
  rw [Nat.zero_mul,Nat.add_zero]
  rfl

structure Selected (s t : X) (w p b : ℕ) (J : Matrix (Fin n) (Fin d) ℚ) : Prop where
  head : Header t p b n d
  cur : Cursor t b n d n (select J).1.card
  rows : Packed t w b J (select J).1
  flags : ArrayAt t w (b+1) (mask (select J).1)
  other : ∀ j, j < b+1 ∨ free b n d ≤ j → t.mem j = s.mem j

theorem choose_spec (l : Layout w p b n d) (h : Args s p b n d) (mat : ArrayAt s w p (flat J)) :
    ∃ t, ExecWithin w choose s t (10+loopCost n d) ∧ Selected s t w p b J := by
  obtain ⟨v,setup,g,c,mem⟩ := init_spec l h
  obtain ⟨t,run,h₁,c₁,rows,bits,other⟩ := loop_spec l g c (mat.keep mem)
  rw [basis_end] at c₁ rows bits
  have fit := l.fit
  unfold workBase start at fit
  exact ⟨_,setup.within.seq run,h₁,c₁,rows,⟨by omega,fun v => bits v v.isLt⟩,
    fun j hj => (other j hj).trans (congrFun mem j)⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM

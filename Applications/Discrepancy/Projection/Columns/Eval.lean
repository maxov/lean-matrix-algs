import Applications.Discrepancy.Projection.Columns.Residual

/-! Evaluate all the operands once. Save the column index for
normalization and count the current attempt before branching. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def prepare : Prog :=
  .seq (.op (.const 19 (.rational 0))) <| .seq (.op (.const 20 (.rational 32))) <|
  .seq (.op (.alu .div 21 ![15,20])) <| .seq (.op (.copy 45 42))
    (.op (.alu .wordAdd 43 ![42,25]))

def eval : Prog := .seq forms (.seq squares prepare)
def evalCost (n d : ℕ) := formsCost d+(sqCost n+5)

structure Values (s : X) (J : Matrix (Fin n) (Fin d) ℚ)
    (v : Fin d → ℚ) (E P : Matrix (Fin d) (Fin d) ℚ) (c : Fin d) : Prop where
  mass : s.regs 15 = .inr (weight v (P.col c))
  cost : s.regs 16 = .inr (P.col c ⬝ᵥ (E *ᵥ P.col c))
  res : s.regs 17 = .inr (residual J P c)
  norm : s.regs 18 = .inr (maxAbs (P.col c))
  zero : s.regs 19 = .inr 0
  limit : s.regs 21 = .inr (weight v (P.col c)/32)
  saved : s.regs 45 = .inl c.val
  count : s.regs 43 = .inl (c.val+1)

theorem eval_spec (h : Inputs s w p q r J v E P) (idx : s.regs 42 = .inl c.val) :
    ∃ t, Exec w eval s t (evalCost n d) ∧ Values t J v E P c ∧
      Frame {3,8,9,10,11,15,16,17,18,19,20,21,43,45} ∅ s t := by
  obtain ⟨a,run,f,g,m,keep,mem⟩ := forms_spec h idx
  have ia := (keep 42 (by decide)).trans idx
  obtain ⟨x,sq,z,fr⟩ := squares_spec (c := c) (h.keep keep mem) ia
  have u := (fr.reg 15 (by decide)).trans f
  have ic := (fr.reg 42 (by decide)).trans ia
  have one := (fr.reg 25 (by decide)).trans ((keep 25 (by decide)).trans h.one)
  have aux : ∃ t, Exec w prepare x t 5 ∧ Values t J v E P c :=
    ⟨_,thenDo 4 exec_zero <| thenDo 3 (Rational.exec_literal w 32) <|
      thenDo 2 (exec_div (x := weight v (P.col c)) (y := 32) (by exact u) rfl (by decide)) <|
      thenDo 1 (exec_copy (n := c.val) (by exact ic) (c.isLt.trans h.hd))
        (exec_wordAdd (u := c.val) (v := 1) (by exact ic) (by exact one)
          (lt_of_le_of_lt c.isLt h.hd)),
      u,(fr.reg 16 (by decide)).trans g,z,(fr.reg 18 (by decide)).trans m,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,prep,out⟩ := aux
  have e : Exec w eval s t (evalCost n d) := run.seq (sq.seq prep)
  exact ⟨_,e,out,Frame.scratch e.within _ (by decide)⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns

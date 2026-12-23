import Applications.Discrepancy.Projection.Columns.Totals

/-! Read one coordinate of a strided column. The row counter is 3.
After the last attempt, normalization uses the saved column number. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def fetch (ptr col : Fin 48) : Prog :=
  .seq (.op (.alu .wordMul 10 ![3,27])) <| .seq (.op (.alu .wordAdd 10 ![10,col]))
    (loadAt 8 11 ptr 10)

theorem fetch_spec {M : Matrix (Fin n) (Fin d) ℚ} {ptr col : Fin 48} (j : Fin n)
    (hd : d < 2^w) (hn : n < 2^w) (dim : s.regs 27 = .inl d)
    (row : s.regs 3 = .inl j.val) (idx : s.regs col = .inl c.val) (base : s.regs ptr = .inl p)
    (mat : ArrayAt s w p (flat M)) (avoid : ptr ≠ 10 ∧ col ≠ 10) :
    ∃ t, Exec w (fetch ptr col) s t 4 ∧ t.regs 8 = .inr (M j c) ∧
      t.regs 10 = .inl (j.val*d+c.val) ∧ Frame {8,10,11} ∅ s t := by
  have fit := mat.fit
  have off : j.val*d+c.val < n*d := by rw [add_comm,mul_comm j.val]; exact offset_lt j c
  have cell : s.mem (p+(j.val*d+c.val)) = .inr (M j c) := by rw [← Nat.add_assoc]; exact atCell mat j c
  have aux : ∃ t, Exec w (fetch ptr col) s t 4 ∧ t.regs 8 = .inr (M j c) ∧
      t.regs 10 = .inl (j.val*d+c.val) :=
    ⟨_,thenDo 3 (exec_wordMul row dim (j.isLt.trans hn) hd (by omega)) <|
       thenDo 2 (exec_wordAdd (u := j.val*d) (v := c.val) rfl
         (by simp [Data.set,avoid.2,idx]) (by omega))
         (exec_loadFieldAt (a := p) (i := j.val*d+c.val) (by simp [Data.set,avoid.1,base])
           rfl (by omega) cell),rfl,rfl⟩
  obtain ⟨t,run,x,o⟩ := aux
  refine ⟨_,run,x,o,Frame.scratch run.within _ ?_⟩
  rfl

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns

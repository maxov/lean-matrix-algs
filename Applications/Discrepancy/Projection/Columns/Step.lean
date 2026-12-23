import Applications.Discrepancy.Projection.Columns.Decision

/-! A failed test advances to the next column. Success saves the
matching index and norm, with the cursor set to the loop endpoint. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

structure Ready (s : X) (w p q r b : ℕ) (J : Matrix (Fin n) (Fin d) ℚ)
    (v : Fin d → ℚ) (E P : Matrix (Fin d) (Fin d) ℚ) (i : ℕ) : Prop
    extends Inputs s w p q r J v E P where
  out : s.regs 41 = .inl b
  idx : s.regs 42 = .inl i
  count : s.regs 43 = .inl i
  flag : s.regs 44 = .inl 0
  len : s.regs 46 = .inl 0

abbrev Answer (d : ℕ) := Option (Fin d × (Fin d → ℚ))

structure Done (s : X) (w p b : ℕ) (P : Matrix (Fin d) (Fin d) ℚ)
    (z : Answer d) (m : ℕ) : Prop where
  one : s.regs 25 = .inl 1
  cols : s.regs 27 = .inl d
  ptr : s.regs 38 = .inl p
  out : s.regs 41 = .inl b
  idx : s.regs 42 = .inl d
  count : s.regs 43 = .inl m
  proj : ArrayAt s w p (flat P)
  le : m ≤ d
  hit : match z with
    | none => s.regs 44 = .inl 0 ∧ s.regs 46 = .inl 0
    | some (j,x) => s.regs 44 = .inl 1 ∧ s.regs 46 = .inl d ∧
        s.regs 45 = .inl j.val ∧ s.regs 18 = .inr (maxAbs (P.col j)) ∧
        x = normalize (P.col j) ∧ m = j.val+1

def attempt : Prog := .seq eval decideColumn
def attemptTime (n d : ℕ) := evalCost n d + 8

theorem attempt_spec (h : Ready s w p q r b J v E P c.val) :
    ∃ t, ExecWithin w attempt s t (attemptTime n d) ∧
      if passes J v E (P.col c) then
        Done t w p b P (some (c,normalize (P.col c))) (c.val+1)
      else Ready t w p q r b J v E P (c.val+1) := by
  obtain ⟨a,run,z,f⟩ := eval_spec (c := c) h.toInputs h.idx
  have col := (f.reg 27 (by decide)).trans h.cols
  have hd := h.hd
  have next := lt_of_le_of_lt c.isLt hd
  by_cases yes : passes J v E (P.col c) = true
  · have hit : Exec w accept a (((a.set 42 (.inl d)).set 44 (.inl 1)).set 46 (.inl d)) 3 :=
      thenDo 2 (exec_copy col hd) <| thenDo 1 (exec_word (by omega : 1 < 2^w))
        (exec_copy (n := d) (by exact col) hd)
    refine ⟨_,run.within.seq (accept_run z yes hit),?_⟩
    rw [ite_eq_left yes]
    exact ⟨(f.reg 25 (by decide)).trans h.one,col,(f.reg 38 (by decide)).trans h.ptr,
      (f.reg 41 (by decide)).trans h.out,rfl,z.count,h.proj.keep f.mem_eq,c.isLt,
      rfl,rfl,z.saved,z.norm,rfl,rfl⟩
  · have miss : Exec w reject a (a.set 42 (.inl (c.val+1))) 1 := exec_copy z.count next
    refine ⟨_,run.within.seq (reject_run z (Bool.eq_false_iff.mpr yes) miss),?_⟩
    rw [ite_eq_right yes]
    exact ⟨⟨(f.reg 25 (by decide)).trans h.one,(f.reg 26 (by decide)).trans h.rows,col,
      (f.reg 38 (by decide)).trans h.ptr,(f.reg 39 (by decide)).trans h.ker,
      (f.reg 40 (by decide)).trans h.cost,h.proj.keep f.mem_eq,h.jp.keep f.mem_eq,
      h.ep.keep f.mem_eq,h.wt.keep f.mem_eq,h.hn⟩,
      (f.reg 41 (by decide)).trans h.out,rfl,z.count,
      (f.reg 44 (by decide)).trans h.flag,(f.reg 46 (by decide)).trans h.len⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns

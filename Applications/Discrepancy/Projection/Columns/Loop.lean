import Applications.Discrepancy.Projection.Columns.Step

/-! The loop bound depends on the actual number of tested columns.
The last test is charged even on the empty input. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def loop : Prog := .loop (belowLength 42 27) attempt
def loopTime (n d k : ℕ) := k*(attemptTime n d+2)+2

theorem loop_spec (l : List (Fin d)) (ord : ∀ u : Fin l.length, (l.get u).val = i+u.val)
    (size : i+l.length = d) (h : Ready s w p q r b J v E P i) :
    let z := scanAux J v E P l
    ∃ t, ExecWithin w loop s t (loopTime n d z.2) ∧ Done t w p b P z.1 (i+z.2) := by
  induction l generalizing i s with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at size
    subst i
    have stop : Exec w loop s s 2 :=
      .loop_exit ((belowLength_eval h.hd le_rfl h.idx h.cols).trans (by simp))
    simp only [scanAux,loopTime,zero_mul,zero_add,add_zero]
    exact ⟨_,stop.within,h.one,h.cols,h.ptr,h.out,h.idx,h.count,h.proj,le_rfl,h.flag,h.len⟩
  | cons c l ih =>
    have fst : c.val = i := by simpa using ord ⟨0,by simp⟩
    subst i
    have go := (belowLength_eval h.hd c.isLt.le h.idx h.cols).trans
      (show some (decide (c.val < d)) = some true by simp)
    obtain ⟨a,step,h₁⟩ := attempt_spec (c := c) h
    rw [scanAux]
    dsimp only
    split
    · rename_i yes
      rw [ite_eq_left yes] at h₁
      have stop : Exec w loop a a 2 :=
        .loop_exit ((belowLength_eval h.hd le_rfl h₁.idx h₁.cols).trans (by simp))
      simp only [loopTime,one_mul]
      exact ⟨_,.loop_iter go step stop.within,h₁⟩
    · rename_i no
      rw [ite_eq_right no] at h₁
      have later (u : Fin l.length) : (l.get u).val = c.val+1+u.val := by
        have f := ord u.succ
        change (l.get u).val = c.val+(u.val+1) at f
        omega
      rw [List.length_cons] at size
      obtain ⟨t,run,g⟩ := ih later (by omega) h₁
      let k := (scanAux J v E P l).2
      rw [show loopTime n d (k+1) = attemptTime n d+loopTime n d k+2 by unfold loopTime; ring,
        show c.val+(k+1) = c.val+1+k by omega]
      exact ⟨_,.loop_iter go step run,g⟩

def search : Prog :=
  .seq (.op (.const 42 (.word 0))) <| .seq (.op (.const 43 (.word 0))) <|
  .seq (.op (.const 44 (.word 0))) <| .seq (.op (.const 46 (.word 0))) loop

theorem search_spec (h : Inputs s w p q r J v E P) (out : s.regs 41 = .inl b) :
    let z := scanAux J v E P (List.finRange d)
    ∃ t, ExecWithin w search s t (4+loopTime n d z.2) ∧ Done t w p b P z.1 z.2 := by
  let a := (((s.set 42 (.inl 0)).set 43 (.inl 0)).set 44 (.inl 0)).set 46 (.inl 0)
  have start : Ready a w p q r b J v E P 0 :=
    ⟨⟨h.one,h.rows,h.cols,h.ptr,h.ker,h.cost,h.proj.keep rfl,h.jp.keep rfl,
      h.ep.keep rfl,h.wt.keep rfl,h.hn⟩,out,rfl,rfl,rfl,rfl⟩
  obtain ⟨t,run,g⟩ := loop_spec (List.finRange d)
    (fun u => by simp [List.get_eq_getElem]) (by simp) start
  rw [Nat.zero_add] at g
  rw [show 4 = 1+(1+(1+1)) by decide]
  simp only [Nat.add_assoc]
  have fit := Nat.two_pow_pos w
  exact ⟨_,(exec_word fit).within.seq <| (exec_word fit).within.seq <|
    (exec_word fit).within.seq <| (exec_word fit).within.seq run,g⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns

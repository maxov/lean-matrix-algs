import Applications.Discrepancy.Projection.Basis.Layout

/-! Copy only the new row. A failed independence test leaves the
cursor unchanged, so the next row overwrites that tentative append. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}

theorem atCell (h : ArrayAt s w p (flat J)) (u : Fin n) (v : Fin d) :
    s.mem (p+u.val*d+v.val) = .inr (J u v) := by
  have e := h.cell (finProdFinEquiv (u,v))
  rw [flat_apply] at e
  rw [show p+u.val*d+v.val = p+(v.val+d*u.val) by ring]
  exact e

theorem append (l : Layout w p b n d) (h : Earlier S u) (old : Packed t w b J S)
    (new : ∀ v : Fin d, t.mem (start b n+S.card*d+v.val) = .inr (J u v)) :
    Packed t w b J (insert u S) := by
  refine ⟨(l.rank (insert u S)).sep.trans_lt l.fit,?_⟩
  intro z
  have addr : start b n+z.val = start b n+z.divNat.val*d+z.modNat.val := by
    have e : z.modNat.val+d*z.divNat.val = z.val := congrArg Fin.val
      (finProdFinEquiv.apply_symm_apply z)
    rw [mul_comm z.divNat.val]
    omega
  rw [addr,flat,h.packed]
  split
  · rename_i lt
    exact atCell old ⟨_,lt⟩ _
  · have := h.card
    rw [show z.divNat.val = S.card by omega]
    exact new _

def copySlots : Tabulate 48 := ⟨3,27,25,32,8,10,by decide,by decide⟩

def pack : Prog :=
  .seq (.op (.alu .wordMul 5 ![34,27])) <|
  .seq (.op (.alu .wordAdd 5 ![28,5])) (copySlots.copy 5)

theorem pack_spec (l : Layout w p b n d) (h : Header s p b n d)
    (cur : Cursor s b n d u.val S.card) (earlier : Earlier S u)
    (mat : ArrayAt s w p (flat J)) (old : Packed s w b J S) :
    ∃ t, Exec w pack s t (1+(1+(1+(d*7+2)))) ∧
      (∀ r : Fin 48, 24 ≤ r → t.regs r = s.regs r) ∧
      UnchangedOutside s t (start b n+S.card*d) d ∧
      Packed t w b J S ∧ Packed t w b J (insert u S) := by
  have dest := (l.rank (insert u S)).sep
  rw [earlier.card,Nat.succ_mul,← Nat.add_assoc] at dest
  have bound := dest.trans_lt l.fit
  have src : p+u.val*d+d ≤ b := by
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ u.isLt) _).trans l.sep
  have space := mat.fit
  have le := Nat.mul_le_mul_right d u.isLt.le
  let a := (s.set 5 (.inl (u.val*d))).set 5 (.inl (p+u.val*d))
  have save (r : Fin 48) (hr : 24 ≤ r) : a.regs r = s.regs r := by
    simp [a,Data.set,show r ≠ 5 by omega]
  have startRun : Exec (M := Q) (r := 48) w (.op (.alu .wordMul 5 ![34,27])) s (s.set 5 (.inl (u.val*d))) 1 :=
    exec_wordMul cur.idx h.cols (u.isLt.trans l.rows) l.cols (by omega)
  have add : Exec (M := Q) (r := 48) w (.op (.alu .wordAdd 5 ![28,5])) (s.set 5 (.inl (u.val*d))) a 1 :=
    exec_wordAdd (by exact h.src) rfl (by omega)
  let P (r : Fin 48) := r = 5 ∨ 24 ≤ r
  obtain ⟨t,run,_,out,keep,away⟩ := copySlots.copy_spec (s := a) (w := w) (src := 5)
    (q := p+u.val*d) P (z := fun v : Fin d => .inr (J u v))
    (fun r hr => by change r ≠ 3 ∧ r ≠ 10 ∧ r ≠ 8; unfold P at hr; omega)
    (by decide) (by decide) (by decide) h.one h.cols cur.tail rfl
    l.cols bound.le (by unfold start at bound; omega) (Or.inl (by unfold start; omega))
    (atCell mat u) (fun _ => rfl)
  have mem : UnchangedOutside s t (start b n+S.card*d) d := away
  have prior := mem.array old (Or.inl le_rfl)
  exact ⟨_,startRun.seq (add.seq run),fun r hr => (keep r (Or.inr hr)).trans (save r hr),
    mem,prior,append l earlier prior out⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM

import Applications.Discrepancy.Projection.Basis.Rank

/-! The returned rank bit is both the membership flag and the branch
condition for committing a tentative row. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}

def advance : Prog :=
  .seq (.op (.alu .wordAdd 31 ![31,25])) (.op (.alu .wordAdd 32 ![32,27]))

def accept : Prog :=
  .seq (.op (.const 8 (.rational 0))) (.branch (.test .lt ![8,7]) advance .skip)

theorem accept_spec (l : Layout w p b n d) (h : Header s p b n d)
    (cur : Cursor s b n d u.val (basis J u.val).card)
    (out : s.regs 7 = .inr (flag J (insert u (basis J u.val)))) :
    ∃ t, ExecWithin w accept s t 4 ∧ Cursor t b n d u.val (basis J (u.val+1)).card ∧
      Frame {8,31,32} ∅ s t := by
  let S := basis J u.val
  have eq := (before J u).card
  have rows := (card_le (insert u S)).trans_lt l.rows
  have fit := (l.rank (insert u S)).sep.trans_lt l.fit
  change (insert u S).card = S.card+1 at eq
  rw [eq] at rows fit
  rw [Nat.succ_mul,← Nat.add_assoc] at fit
  let a := s.set 8 (.inr 0)
  have cmp := lt_eval (s := a) (a := 8) (b := 7) (x := 0) w rfl out
  have aux : ∃ t, ExecWithin w accept s t 4 ∧ Cursor t b n d u.val (basis J (u.val+1)).card := by
    rw [basis_next]
    split
    · rename_i yes
      have test : (Cond.test (M := Q) (r := 48) .lt ![8,7]).eval w a = some true :=
        cmp.trans (by simp [flag,yes])
      have run : ∃ t, Exec w advance a t 2 ∧ Cursor t b n d u.val (insert u S).card := by
        rw [eq]
        refine ⟨_,thenDo 1 (exec_wordAdd (by exact cur.size) (by exact h.one) rows)
          (exec_wordAdd (u := start b n+S.card*d) (v := d) (by exact cur.tail)
            (by exact h.cols) fit),rfl,?_,cur.idx⟩
        rw [Nat.succ_mul,Nat.add_assoc]
        rfl
      obtain ⟨t,step,post⟩ := run
      exact ⟨_,⟨_,le_rfl,exec_zero.seq (.branch_pos test step)⟩,post⟩
    · rename_i no
      exact ⟨a,⟨3,by decide,exec_zero.seq (.branch_neg (cmp.trans (by simp [flag,no])) .skip)⟩,
        cur.size,cur.tail,cur.idx⟩
  obtain ⟨t,run,endPtr⟩ := aux
  exact ⟨_,run,endPtr,Frame.scratch run _ (by decide)⟩

def record : Prog :=
  .seq (storeAt 7 8 29 34) (.op (.alu .wordAdd 34 ![34,25]))

theorem record_spec (l : Layout w p b n d) (h : Header s p b n d)
    (cur : Cursor s b n d u.val k) {z : ℚ} (out : s.regs 7 = .inr z) :
    ∃ t, Exec w record s t 3 ∧ Header t p b n d ∧ Cursor t b n d (u.val+1) k ∧
      t.mem (b+1+u.val) = .inr z ∧ ∀ j, j ≠ b+1+u.val → t.mem j = s.mem j := by
  have fit := l.fit
  unfold workBase start at fit
  have run := exec_storeFieldAt (w := w) (tmp := 8) h.flags cur.idx (by omega) (by decide) out
  refine ⟨_,thenDo 1 run (exec_wordAdd (u := u.val) (v := 1) (by exact cur.idx)
    (by exact h.one) (by omega)),h.keep ?_,⟨cur.size,cur.tail,rfl⟩,
    Function.update_self ..,fun _ ne => Function.update_of_ne ne _ _⟩
  intro r hr live
  simp [Data.set,Data.write,show r ≠ 34 by omega,show r ≠ 8 by omega]

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM

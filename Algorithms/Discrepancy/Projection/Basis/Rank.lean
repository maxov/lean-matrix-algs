import Algorithms.Discrepancy.Projection.Basis.Pack
import Algorithms.Machine.Memory.Scratch

/-! Run the dense Gram decision on the packed prefix including the
candidate. Restore the caller's view of the shared memory afterwards. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}

def setup : Prog :=
  .seq (.op (.copy 1 25)) <| .seq (.op (.alu .wordAdd 14 ![31,25])) <|
  .seq (.op (.copy 13 27)) <| .seq (.op (.alu .wordMul 2 ![13,14])) <|
  .seq (.op (.copy 5 30)) (.op (.copy 4 33))

def rank : Prog := .seq setup (lift (Rational.block rankTest))

def flag (J : Matrix (Fin n) (Fin d) ℚ) (S : Finset (Fin n)) : ℚ :=
  if test J S then 1 else 0

theorem flag_eq (J : Matrix (Fin n) (Fin d) ℚ) (S : Finset (Fin n)) :
    MatrixAlgorithms.Rational.independent ⟨S.card,d,packedRows J S⟩ = flag J S := by
  simp only [MatrixAlgorithms.Rational.independent,flag,test_det,ne_eq,ite_not]

theorem rank_spec (l : Layout w p b n d) (h : Header s p b n d)
    (cur : Cursor s b n d u.val S.card) (earlier : Earlier S u)
    (input : Packed s w b J (insert u S)) :
    ∃ t, Exec w rank s t (6+rankTime (insert u S).card d) ∧
      (∀ r : Fin 48, 24 ≤ r → t.regs r = s.regs r) ∧
      UnchangedOutside s t (workBase b n d) (gramSpace (insert u S).card d) ∧
      t.regs 7 = .inr (flag J (insert u S)) := by
  let T := insert u S
  have fit := l.fit
  have hk := (card_le T).trans_lt l.rows
  have hc : S.card+1 = T.card := earlier.card.symm
  have hd : d*T.card < 2^w := by
    rw [mul_comm]
    exact (Nat.le_add_left ..).trans_lt input.fit
  have le : start b n < 2^w := (Nat.le_add_right ..).trans_lt input.fit
  have unit : 1 < 2^w := by unfold start at le; omega
  have init : ∃ t, Exec w setup s t 6 ∧ t.regs 1 = .inl 1 ∧
      t.regs 2 = .inl (d*T.card) ∧ t.regs 5 = .inl (start b n) ∧
      t.regs 4 = .inl (workBase b n d) ∧ t.regs 14 = .inl T.card ∧ t.regs 13 = .inl d := by
    rw [← hc] at hk hd ⊢
    exact ⟨_,thenDo 5 (exec_copy h.one unit) <|
      thenDo 4 (exec_wordAdd (u := S.card) (v := 1) (by exact cur.size) (by exact h.one) hk) <|
      thenDo 3 (exec_copy (n := d) (by exact h.cols) l.cols) <|
      thenDo 2 (exec_wordMul (i := d) (j := S.card+1) rfl rfl l.cols hk hd) <|
      thenDo 1 (exec_copy (n := start b n) (by exact h.dest) le)
        (exec_copy (n := workBase b n d) (by exact h.tmp) fit),rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨a,prep,one,len,src,dst,rows,cols⟩ := init
  have f := Frame.scratch prep.within {1,2,4,5,13,14} (by decide)
  have g : ArrayAt (view a) w (start b n) (flat (packedRows J T)) :=
    ⟨input.fit,fun i => (congrFun f.mem_eq _).trans (input.cell i)⟩
  obtain ⟨c,run,out,mem⟩ := MatrixAlgorithms.Rational.rank_call (s := view a) (l.rank T)
    one len src dst rows cols g
  rw [flag_eq] at out
  exact ⟨_,prep.seq (Registers.exec bank run),
    fun r hr => (high a c r hr).trans (f.reg r (by simp; omega)),
    fun j hj => (mem j hj).trans (congrFun f.mem_eq _),(Registers.read bank a c 7).trans out⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM

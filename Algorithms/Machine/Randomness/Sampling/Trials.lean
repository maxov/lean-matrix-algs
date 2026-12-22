module

public import Algorithms.Machine.Randomness.Sampling.Draw

/-! The sampler stops at the first in-range value. Both sides of the
acceptance test take three instructions. -/

@[expose] public section

namespace RAMLib.Sampler
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
open Cslib.BitString Cslib.Probability

def check : Block :=
  .branch (belowLength 6 2)
    (.seq (.op (.const 9 (.word 1))) (.op (.const 3 (.word 0))))
    (.op (.alu .wordSub 3 ![3,1]))

def trials : Block := .loop (belowLength 0 3) (.seq draw check)

def returned {n : ℕ} (s : D) (w : ℕ) (result : Option (Fin n)) : Prop :=
  s.regs 9 = .inl result.isSome.toNat ∧
    ∃ v < 2^w, s.regs 6 = .inl v ∧ ∀ i, result = some i → v = i.val

def width (n : ℕ) := Nat.clog 2 n

def used (n k : ℕ) (l : List Bool) :=
  Tape.blocks (uniformFinRejectionSpec n) k l

def result (n k : ℕ) (l : List Bool) :=
  (uniformFinRejectionSpec n).decodeTrials k l

theorem trials_spec {s : D} {w p n k : ℕ} {l : List Bool}
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (size : s.regs 2 = .inl n) (left : s.regs 3 = .inl k)
    (cur : s.regs 4 = .inl p) (len : s.regs 5 = .inl (width n))
    (acc : ∃ v < 2^w, s.regs 6 = .inl v) (flag : s.regs 9 = .inl 0)
    (tape : TapeAt s p l) (enough : k * width n ≤ l.length)
    (fk : k < 2^w) (fit : 2^width n < 2^w) (room : p + l.length < 2^w) :
    ∃ t, Exec w trials s t (used n k l * (7*width n+9)+2) ∧
      t.regs 4 = .inl (p+used n k l * width n) ∧ returned t w (result n k l) ∧
      Frame {3,4,6,7,8,9} ∅ s t := by
  induction k generalizing p l s with
  | zero =>
    obtain ⟨v,hv,reg⟩ := acc
    rw [show used n 0 l = 0 from rfl,zero_mul,zero_mul,zero_add,Nat.add_zero]
    exact ⟨s,.loop_exit ((belowLength_eval fk le_rfl zero left).trans (by simp)),cur,
      ⟨flag,v,hv,reg,fun i e => nomatch e⟩,.refl _⟩
  | succ k ih =>
    rw [Nat.succ_mul] at enough
    have guard := (belowLength_eval fk (Nat.zero_le _) zero left).trans
      (show some (decide (0 < k+1)) = some true by simp)
    obtain ⟨d,read,cursor,digit,fr⟩ := draw_spec one cur len tape
      (by omega) fit (by omega)
    let v := binaryValue (l.take (width n))
    have bound : v < 2^w :=
      (binaryValue_lt_two_pow _).trans_le ((Nat.pow_le_pow_right (by decide)
        (List.length_take_le (width n) l)).trans fit.le)
    have valid := (Nat.le_pow_clog Nat.one_lt_two n).trans_lt fit
    have test := wordLt_eval bound valid digit ((fr.reg 2 (by decide)).trans size)
    have sub : Frame {3,4,6,7,8,9} ∅ s d := fr.mono (by intro i hi; simp at hi ⊢; tauto) le_rfl
    have stop := Nat.two_pow_pos w
    have unit : 1 < 2^w := by omega
    by_cases ok : v < n
    · let e := (d.set 9 (.inl 1)).set 3 (.inl 0)
      have yes : Exec w check d e 3 :=
        .branch_pos (test.trans (by simp [ok])) ((exec_word unit).seq (exec_word stop))
      have leave : Exec w trials e e 2 := .loop_exit
        ((belowLength_eval (idx := 0) (len := 3) (s := e) stop le_rfl
          ((fr.reg 0 (by decide)).trans zero) rfl).trans (by simp))
      have used_one : used n (k+1) l = 1 := by
        rw [used,Tape.blocks]
        simp [uniformFinRejectionSpec,finCutoffSpec,Fin.ofNat?,show binaryValue
          (l.take (Nat.clog 2 n)) < n from ok]
      have value : result n (k+1) l = some ⟨v,ok⟩ := by
        rw [result,BlockRejectionSpec.decodeTrials_succ]
        simp [uniformFinRejectionSpec,finCutoffSpec,Fin.ofNat?,show binaryValue
          (l.take (Nat.clog 2 n)) < n from ok]
        rfl
      rw [used_one,value,one_mul,one_mul,
        show 7*width n+9+2 = (7*width n+4+3)+2+2 by omega]
      refine ⟨e,.loop_iter (m := 7*width n+4+3) (n := 2) guard (read.seq yes) leave,cursor,⟨rfl,v,bound,digit,?_⟩,?_⟩
      · rintro _ h
        cases h
        rfl
      · exact (sub.trans ((Frame.set ..).mono (by simp) le_rfl)).trans
          ((Frame.set ..).mono (by simp) le_rfl)
    · let e := d.set 3 (.inl k)
      have no : Exec w check d e 3 :=
        .branch_neg (test.trans (by simp [ok]))
          (exec_wordSub ((fr.reg 3 (by decide)).trans left)
            ((fr.reg 1 (by decide)).trans one) fk (by omega))
      have move : TapeAt e (p+width n) (l.drop (width n)) := by
        intro i h
        rw [List.getElem_drop,Nat.add_assoc]
        exact (congrFun fr.mem_eq _).trans (tape _ _)
      obtain ⟨t,rest,pos,out,frame⟩ := ih (s := e) ((fr.reg 0 (by decide)).trans zero)
        ((fr.reg 1 (by decide)).trans one) ((fr.reg 2 (by decide)).trans size)
        rfl cursor ((fr.reg 5 (by decide)).trans len) ⟨v,bound,digit⟩
        ((fr.reg 9 (by decide)).trans flag) move (by rw [List.length_drop]; omega)
        (by omega) (by rw [List.length_drop]; omega)
      have used_more : used n (k+1) l = used n k (l.drop (width n))+1 := by
        rw [used,Tape.blocks]
        simp [uniformFinRejectionSpec,finCutoffSpec,Fin.ofNat?,show ¬binaryValue
          (l.take (Nat.clog 2 n)) < n from ok]
        rfl
      have value : result n (k+1) l = result n k (l.drop (width n)) := by
        rw [result,BlockRejectionSpec.decodeTrials_succ]
        simp [uniformFinRejectionSpec,finCutoffSpec,Fin.ofNat?,show ¬binaryValue
          (l.take (Nat.clog 2 n)) < n from ok]
        rfl
      rw [used_more,value]
      generalize used n k (l.drop (width n)) = j at *
      rw [Nat.succ_mul j,Nat.succ_mul j,show j*(7*width n+9)+(7*width n+9)+2 =
        (7*width n+4+3)+(j*(7*width n+9)+2)+2 by omega]
      exact ⟨t,.loop_iter (m := 7*width n+4+3) (n := j*(7*width n+9)+2) guard (read.seq no) rest, pos.trans (by congr 1; omega),out,
        (sub.trans ((Frame.set ..).mono (by simp) le_rfl)).trans frame⟩

end
end RAMLib.Sampler

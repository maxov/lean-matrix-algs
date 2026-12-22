module

public import Algorithms.Machine.Algebraic.Array
public import Algorithms.Machine.IntegerSearch.Clog
public import Algorithms.Foundations.Probability.Rejection

/-! Read one binary block from a word tape, starting at an arbitrary cursor. -/

@[expose] public section

namespace RAMLib.Sampler
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Cslib.BitString

abbrev D := Data real 12
abbrev Block := Code real 12

def TapeAt (s : D) (p : ℕ) (l : List Bool) : Prop :=
  ∀ (i : ℕ) (h : i < l.length), s.mem (p+i) = .inl l[i].toNat

def digit : Block :=
  .seq (.op (.load 8 4)) <| .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (.op (.alu .wordAdd 6 ![6,6])) <| .seq (.op (.alu .wordAdd 6 ![6,8])) <|
  .op (.alu .wordAdd 7 ![7,1])

def draw : Block :=
  .seq (.op (.const 6 (.word 0))) <| .seq (.op (.const 7 (.word 0))) <|
    .loop (belowLength 7 5) digit

variable {s : D} {l : List Bool} {p w b : ℕ}

theorem draw_spec (one : s.regs 1 = .inl 1) (cur : s.regs 4 = .inl p)
    (len : s.regs 5 = .inl b) (tape : TapeAt s p l) (enough : b ≤ l.length)
    (fit : 2^b < 2^w) (room : p + b < 2^w) :
    ∃ t, Exec w draw s t (7*b+4) ∧ t.regs 4 = .inl (p+b) ∧
      t.regs 6 = .inl (binaryValue (l.take b)) ∧ Frame {4,6,7,8} ∅ s t := by
  let I (i : ℕ) (d : D) :=
    d.regs 4 = .inl (p+i) ∧ d.regs 6 = .inl (binaryValue (l.take i)) ∧
    d.regs 7 = .inl i ∧ Frame {4,6,7,8} ∅ s d
  have init : I 0 ((s.set 6 (.inl 0)).set 7 (.inl 0)) :=
    ⟨cur,rfl,rfl,((Frame.set ..).mono (by simp) le_rfl).trans ((Frame.set ..).mono (by simp) le_rfl)⟩
  have step (i : ℕ) (d : D) (h : I i d) (hi : i < b) :
      ∃ e, Exec w digit d e 5 ∧ I (i+1) e := by
    obtain ⟨atPos,val,index,fr⟩ := h
    have oi := (fr.reg 1 (by decide)).trans one
    have il := hi.trans_le enough
    have cell : d.mem (p+i) = .inl l[i].toNat := by rw [fr.mem_eq,tape i il]
    have next : binaryValue (l.take (i+1)) =
        binaryValue (l.take i) + binaryValue (l.take i) + l[i].toNat := by
      rw [List.take_succ_eq_append_getElem il,binaryValue_snoc,two_mul]
    have bound := (binaryValue_lt_two_pow (l.take (i+1))).trans_le
      (Nat.pow_le_pow_right (by decide) (show (l.take (i+1)).length ≤ b by simp; omega))
    rw [next] at bound
    refine ⟨_,thenDo 4 (exec_read atPos cell (by omega) (decide_eq_true (by omega))) <|
      thenDo 3 (exec_wordAdd (u := p+i) (v := 1) (by exact atPos) (by exact oi) (by omega)) <|
      thenDo 2 (exec_wordAdd (u := binaryValue (l.take i)) (v := binaryValue (l.take i))
        (by exact val) (by exact val) (by omega)) <|
      thenDo 1 (exec_wordAdd (u := binaryValue (l.take i)+binaryValue (l.take i))
        (v := l[i].toNat) rfl rfl (by omega)) <|
      exec_wordAdd (u := i) (v := 1) (by exact index) (by exact oi) (by omega),?_,?_,rfl,?_⟩
    · rw [← Nat.add_assoc]; rfl
    · rw [next]; rfl
    · refine ⟨?_,fr.mem⟩
      intro j hj
      have := fr.reg j hj
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hj
      simp [Data.set,hj.1,hj.2.1,hj.2.2.1,hj.2.2.2,this]
  obtain ⟨t,run,done⟩ := scanExact (w := w) 7 5 (by omega : b < 2^w) I
    (fun _ _ h => ⟨h.2.2.1,(h.2.2.2.reg 5 (by decide)).trans len⟩) init step
  rw [show 7*b+4 = 1+(1+(b*(5+2)+2)) by omega]
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).seq ((exec_word (Nat.two_pow_pos w)).seq run),
    done.1,done.2.1,done.2.2.2⟩

end
end RAMLib.Sampler

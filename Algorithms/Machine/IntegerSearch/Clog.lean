module

public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.Algebraic.Scan

/-! Compute the ceiling logarithm and rounded power with two scratch registers. -/

@[expose] public section

namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool} {r : ℕ}

def clog2 (arg one count power : Fin r) : Code (model K less) r :=
  .seq (.op (.const count (.word 0))) <| .seq (.op (.const power (.word 1))) <|
    .loop (belowLength power arg) <|
      .seq (.op (.alu .wordAdd power ![power,power])) (.op (.alu .wordAdd count ![count,one]))

theorem clog2_spec {w n : ℕ} {s : Data (model K less) r} {arg one : Fin r}
    (count power : Fin r) (input : s.regs arg = .inl n) (inc : s.regs one = .inl 1)
    (fit : 2 ^ Nat.clog 2 n < 2 ^ w)
    (ne : count ≠ power) (a : arg ∉ ({count,power} : Set (Fin r)))
    (o : one ∉ ({count,power} : Set (Fin r))) :
    ∃ t, Exec w (clog2 arg one count power) s t (4*Nat.clog 2 n+4) ∧
      t.regs count = .inl (Nat.clog 2 n) ∧ t.regs power = .inl (2^Nat.clog 2 n) ∧
      Frame {count,power} ∅ s t := by
  let I (i : ℕ) (d : Data (model K less) r) :=
    d.regs count = .inl i ∧ d.regs power = .inl (2^i) ∧ Frame {count,power} ∅ s d
  have fn := (Nat.le_pow_clog Nat.one_lt_two n).trans_lt fit
  have fc := (Nat.lt_two_pow_self (n := Nat.clog 2 n)).trans fit
  have fp (i : ℕ) (hi : i ≤ Nat.clog 2 n) := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans_lt fit
  let body : Code (model K less) r :=
    .seq (.op (.alu .wordAdd power ![power,power])) (.op (.alu .wordAdd count ![count,one]))
  have run (i j : ℕ) (e : i+j = Nat.clog 2 n) (d : Data (model K less) r) (h : I i d) :
      ∃ t, Exec w (.loop (belowLength power arg) body) d t (4*j+2) ∧ I (Nat.clog 2 n) t := by
    induction j generalizing i d with
    | zero =>
      simp only [Nat.add_zero] at e
      subst i
      exact ⟨d,.loop_exit ((wordLt_eval fit fn h.2.1 ((h.2.2.reg arg a).trans input)).trans
        (by simp [Nat.le_pow_clog Nat.one_lt_two n])),h⟩
    | succ j ih =>
      have hi : i < Nat.clog 2 n := by omega
      have lt := Nat.pow_lt_of_lt_clog hi
      have sum : 2^i + 2^i = 2^(i+1) := by rw [pow_succ,mul_two]
      have twice := exec_wordAdd (dst := power) h.2.1 h.2.1
        (sum.trans_lt (fp (i+1) hi))
      have tick := exec_wordAdd (dst := count) (a := count) (b := one)
        (x := d.set power (.inl (2^i+2^i))) (u := i) (v := 1)
        (by simp [Data.set,ne,h.1]) (by
          have hop : one ≠ power := by simp at o; exact o.2
          simpa [Data.set,hop] using (h.2.2.reg one o).trans inc)
        (by omega : i+1 < 2^w)
      have next : I (i+1) ((d.set power (.inl (2^i+2^i))).set count (.inl (i+1))) :=
        ⟨by simp [Data.set],by simp [Data.set,ne.symm,sum],
          (h.2.2.trans ((Frame.set ..).mono (by simp) le_rfl)).trans
            ((Frame.set ..).mono (by simp) le_rfl)⟩
      obtain ⟨t,rest,out⟩ := ih (i+1) (by omega) _ next
      rw [show 4*(j+1)+2 = (1+1)+(4*j+2)+2 by omega]
      exact ⟨_,.loop_iter ((wordLt_eval (fp i hi.le) fn h.2.1
        ((h.2.2.reg arg a).trans input)).trans (by simp [lt])) (twice.seq tick) rest,out⟩
  have start : I 0 ((s.set count (.inl 0)).set power (.inl 1)) :=
    ⟨by simp [Data.set,ne],by simp [Data.set],
      ((Frame.set ..).mono (by simp) le_rfl).trans ((Frame.set ..).mono (by simp) le_rfl)⟩
  obtain ⟨t,loop,out⟩ := run 0 _ (Nat.zero_add _) _ start
  rw [show 4*Nat.clog 2 n+4 = 1+(1+(4*Nat.clog 2 n+2)) by omega]
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).seq
    ((exec_word (by simpa using fp 0 (Nat.zero_le _))).seq loop),out⟩

def power2 (arg one count power : Fin r) : Code (model K less) r :=
  .seq (.op (.const count (.word 0))) <| .seq (.op (.const power (.word 1))) <|
    .loop (belowLength count arg) <|
      .seq (.op (.alu .wordAdd power ![power,power])) (.op (.alu .wordAdd count ![count,one]))

theorem power2_spec {w n : ℕ} {s : Data (model K less) r} {arg one : Fin r}
    (count power : Fin r) (input : s.regs arg = .inl n) (inc : s.regs one = .inl 1)
    (fit : 2 ^ n < 2 ^ w)
    (ne : count ≠ power) (a : arg ∉ ({count,power} : Set (Fin r)))
    (o : one ∉ ({count,power} : Set (Fin r))) :
    ∃ t, Exec w (power2 arg one count power) s t (4*n+4) ∧
      t.regs count = .inl (n) ∧ t.regs power = .inl (2^n) ∧
      Frame {count,power} ∅ s t := by
  let I (i : ℕ) (d : Data (model K less) r) :=
    d.regs count = .inl i ∧ d.regs power = .inl (2^i) ∧ Frame {count,power} ∅ s d
  have fc := (Nat.lt_two_pow_self (n := n)).trans fit
  have fp (i : ℕ) (hi : i ≤ n) := (Nat.pow_le_pow_right (by decide : 0 < 2) hi).trans_lt fit
  let body : Code (model K less) r :=
    .seq (.op (.alu .wordAdd power ![power,power])) (.op (.alu .wordAdd count ![count,one]))
  have run (i j : ℕ) (e : i+j = n) (d : Data (model K less) r) (h : I i d) :
      ∃ t, Exec w (.loop (belowLength count arg) body) d t (4*j+2) ∧ I (n) t := by
    induction j generalizing i d with
    | zero =>
      simp only [Nat.add_zero] at e
      subst i
      exact ⟨d,.loop_exit ((wordLt_eval fc fc h.1 ((h.2.2.reg arg a).trans input)).trans
        (by simp)),h⟩
    | succ j ih =>
      have hi : i < n := by omega
      have sum : 2^i + 2^i = 2^(i+1) := by rw [pow_succ,mul_two]
      have twice := exec_wordAdd (dst := power) h.2.1 h.2.1
        (sum.trans_lt (fp (i+1) hi))
      have tick := exec_wordAdd (dst := count) (a := count) (b := one)
        (x := d.set power (.inl (2^i+2^i))) (u := i) (v := 1)
        (by simp [Data.set,ne,h.1]) (by
          have hop : one ≠ power := by simp at o; exact o.2
          simpa [Data.set,hop] using (h.2.2.reg one o).trans inc)
        (by omega : i+1 < 2^w)
      have next : I (i+1) ((d.set power (.inl (2^i+2^i))).set count (.inl (i+1))) :=
        ⟨by simp [Data.set],by simp [Data.set,ne.symm,sum],
          (h.2.2.trans ((Frame.set ..).mono (by simp) le_rfl)).trans
            ((Frame.set ..).mono (by simp) le_rfl)⟩
      obtain ⟨t,rest,out⟩ := ih (i+1) (by omega) _ next
      rw [show 4*(j+1)+2 = (1+1)+(4*j+2)+2 by omega]
      exact ⟨_,.loop_iter ((wordLt_eval (hi.trans fc) fc h.1
        ((h.2.2.reg arg a).trans input)).trans (by simp [hi])) (twice.seq tick) rest,out⟩
  have start : I 0 ((s.set count (.inl 0)).set power (.inl 1)) :=
    ⟨by simp [Data.set,ne],by simp [Data.set],
      ((Frame.set ..).mono (by simp) le_rfl).trans ((Frame.set ..).mono (by simp) le_rfl)⟩
  obtain ⟨t,loop,out⟩ := run 0 _ (Nat.zero_add _) _ start
  rw [show 4*n+4 = 1+(1+(4*n+2)) by omega]
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).seq
    ((exec_word (by simpa using fp 0 (Nat.zero_le _))).seq loop),out⟩

end RAMLib.Algebraic

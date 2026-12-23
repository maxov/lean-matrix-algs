import Applications.Discrepancy.Rounding.Search.Schedule

/-! Decide termination by reading the active dimension itself.
The zero-dimensional state is checked even at fuel zero. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM
noncomputable section

universe u
variable {α : Type u} {m : Machine α} {x y : α} {B k j n w : ℕ} {q : α → ℚ}

open Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic

def empty : Prog :=
  .seq (.op (.load 1 0)) <| .seq
    (.branch (belowLength 0 1) (.op (.const 1 (.word 0))) (.op (.const 1 (.word 1))))
    (.op (.store 0 1))

abbrev countEnc : ValueEncoding Q ℕ := encWord
abbrev boolEnc : ValueEncoding Q Bool := encBool

theorem empty_spec : Realizes empty
    (fun w n (s : X) => 1 < 2^w ∧ n < 2^w ∧ s.regs 0 = .inl 0 ∧ s.mem 0 = .inl n)
    (slice 0 boolEnc) (fun n => decide (n = 0)) (fun _ => 5) (fun _ _ => True) := by
  rintro w n s ⟨fit,room,zero,cell⟩
  let a := s.set 1 (.inl n)
  let b := decide (n = 0)
  let t := a.set 1 (.inl b.toNat)
  have test := belowLength_eval (s := a) (idx := 0) (len := 1) room (Nat.zero_le n) zero rfl
  have branch : ExecWithin w (.branch (belowLength 0 1)
      (.op (.const 1 (.word 0))) (.op (.const 1 (.word 1)))) a t 3 := by
    by_cases h : n = 0
    · subst n
      exact .branch_neg (test.trans (by decide)) (exec_word fit).within
    have run : Exec w (.branch (belowLength 0 1)
        (.op (.const 1 (.word 0))) (.op (.const 1 (.word 1)))) a (a.set 1 (.inl 0)) 2 :=
      .branch_pos (n := 1) (test.trans (by simp [Nat.pos_of_ne_zero h]))
        (exec_word (Nat.two_pow_pos w))
    simpa [t,b,h] using run.within.mono (by decide : 2 ≤ 3)
  have le := (Bool.toNat_le b).trans_lt fit
  have put := Exec.store (k := w) (x := t) (addr := 0) (src := 1) (a := 0)
    (by simp [address,t,a,Data.set,zero]) (by simp [admissible,t,Data.set,le])
  rw [show t.regs 1 = .inl b.toNat by rfl] at put
  refine ⟨_,(exec_read zero cell (Nat.two_pow_pos w) (decide_eq_true room)).within.seq
    (branch.seq put.within),⟨0,zero,Nat.two_pow_pos w,?_,?_,?_⟩,trivial⟩
  · simpa [boolEnc] using fit.le
  · rw [boolEnc,encBool_encode,outputsSlice_cons]
    exact ⟨by simp [Data.write,b],fun _ h => False.elim (by simp at h)⟩
  · intro u hu
    rw [boolEnc,encBool_encode,List.mem_singleton] at hu
    subst u
    exact decide_eq_true le

theorem stopping (hw : 3 ≤ w) (fit : n < 2^w) :
    ∃ t, ExecutesSlice w (empty.program 0) (.initList (.inl 0) (countEnc.encode n))
      (boolEnc.encode (decide (n = 0))) t ∧ t ≤ 6 := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  exact empty_spec.executesSlice (a := n)
    (s := (Cslib.GenericRAM.State.initList (M := Q) (.inl 0) (countEnc.encode n)).data)
    ⟨by omega,fit,rfl,by simp [countEnc,State.initList,Data.init]⟩
    (lt_of_lt_of_le (by decide : empty.size < 2^3) h)

end
end MatrixDiscrepancy.StepCount.Halving

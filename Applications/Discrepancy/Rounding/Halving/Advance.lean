import Applications.Discrepancy.Rounding.Halving.Level

/-! The quadratic threshold is quartered after a failed level.
The exponent and candidate position are independent word counters. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {B k j n w p m : ℕ} {v x : ℚ} {s a t : X} {b : Bool} {l : Level} {ls : List Level}

theorem advance_spec (h : Lane s B k v (n+1) p j 0)
    (space : n+1 < 2^w) (idx : k+1 < 2^w) :
    ∃ t, Exec w advance s t 5 ∧ Lane t B (k+1) v n p 0 0 ∧ t.mem = s.mem := by
  have test := belowLength_eval space (Nat.zero_le _) h.zero h.levels
  rw [decide_eq_true (Nat.succ_pos n)] at test
  let a := (((s.set 3 (.inl n)).set 2 (.inl (k+1))).set 9 (.inr (decrease B k/4))).set 6 (.inl 0)
  have go : Exec w advance s a 5 :=
    .branch_pos (n := 4) test <| thenDo 3 (exec_wordSub h.levels h.one space (by omega)) <|
      thenDo 2 (exec_wordAdd (u := k) (v := 1) (by exact h.index) (by exact h.one) idx) <|
      thenDo 1 (exec_div (x := decrease B k) (y := 4) (by exact h.scale) (by exact h.four) (by decide))
        (exec_word (Nat.two_pow_pos w))
  exact ⟨_,go,⟨⟨h.zero,h.one,rfl,h.unit,h.pot,by rw [decrease_next]; rfl,h.four⟩,
    rfl,h.ptr,h.todo,rfl⟩,rfl⟩

def loopTime (r : Report) := 11*r.levels+15*r.tests+2

structure Found (s : X) (w : ℕ) (z : ℕ × ℕ) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  level : s.regs 2 = .inl z.1
  slot : s.regs 6 = .inl z.2
  levelFit : z.1 < 2^w
  slotFit : z.2 < 2^w

theorem found (h : Lane s B k v 0 p j 0) (ik : k < 2^w) (ij : j < 2^w) :
    Found s w (k,j) := ⟨h.zero,h.one,h.index,h.tried,ik,ij⟩

end
end MatrixDiscrepancy.StepCount.Halving

import Applications.Discrepancy.Rounding.Freeze.Step

/-! The early exit avoids reading or charging the remaining entries. -/
namespace MatrixDiscrepancy.Algorithm.Near
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Gaussian.Exact.RAM (Q X Prog)
open Motion (dt)
noncomputable section

variable {n d r i k w : ℕ} {x : ℚ} {l : List ℚ} {s a t : X}

def inspected (k : ℕ) : List ℚ → ℕ
  | [] => 0
  | x :: l => if 1 < |x|+dt k then 1 else inspected k l+1

theorem inspected_le (k : ℕ) (l : List ℚ) : inspected k l ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih => rw [inspected,List.length_cons]; split <;> omega

def loopTime (k : ℕ) (l : List ℚ) := 13*inspected k l+2

theorem loop_spec (h : Ready s k n i)
    (raw : OutputsSlice s.mem (2+i) (l.map Sum.inr))
    (len : i+l.length = n) (fit : 2+n < 2^w) :
    ∃ t, ExecWithin w loop s t (loopTime k l) ∧
      Answer t w (i+(find k l).1) (find k l).2 := by
  induction l generalizing i s with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst n
    have done : Exec w loop s s 2 :=
      .loop_exit ((belowLength_eval (by omega : i < 2^w) le_rfl h.idx h.len).trans (by simp))
    exact ⟨_,done.within,h.zero,h.one,h.idx,h.val,by simp [find]; omega⟩
  | cons x l ih =>
    rw [List.length_cons] at len
    rw [List.map_cons,outputsSlice_cons] at raw
    have go := belowLength_eval (by omega : n < 2^w) (by omega : i ≤ n) h.idx h.len
    rw [decide_eq_true (by omega : i < n)] at go
    obtain ⟨a,read,g,val,test,mem⟩ := inspect_spec (w := w) h (by omega) raw.1
    rw [find,loopTime,inspected]
    by_cases yes : 1 < |x|+dt k
    · rw [decide_eq_true yes] at test
      obtain ⟨t,take,exit,out⟩ := found g val test (by omega)
      rw [ite_eq_left yes,ite_eq_left yes]
      exact ⟨_,(.loop_iter (T₁ := 6+5) (T₂ := 2) go (read.seq take).within exit.within :
        ExecWithin w loop s t 15),out⟩
    · rw [decide_eq_false yes] at test
      obtain ⟨b,step,z,f⟩ := skip g test (by omega)
      obtain ⟨t,later,out⟩ := ih z (by rw [f,mem,← Nat.add_assoc]; exact raw.2) (by omega)
      rw [ite_eq_right yes,ite_eq_right yes]
      dsimp only
      rw [show i+((find k l).1+1) = i+1+(find k l).1 by omega]
      have run : ExecWithin w loop s t ((6+3)+loopTime k l+2) :=
        .loop_iter go (read.seq step).within later
      exact ⟨_,run.mono (by unfold loopTime; omega),out⟩

end
end MatrixDiscrepancy.Algorithm.Near

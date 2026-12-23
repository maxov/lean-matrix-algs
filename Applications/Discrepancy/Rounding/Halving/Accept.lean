import Applications.Discrepancy.Rounding.Halving.Test

/-! A success clears both loop counters. A failure decrements
only the candidate count. The position is retained in either case. -/
namespace MatrixDiscrepancy.StepCount.Halving
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {B k j n w p m : ℕ} {v x : ℚ} {s a t : X} {b : Bool} {l : Level} {ls : List Level}

def finish : Prog :=
  .branch reject (.op (.alu .wordSub 5 ![5,1]))
    (.seq (.op (.const 5 (.word 0))) (.op (.const 3 (.word 0))))

theorem finish_spec {ok : Bool} (h : Lane s B k v n p j (m+1))
    (fit : m+1 < 2^w) (test : reject.eval w s = some (!ok)) :
    ∃ t, ExecWithin w finish s t 4 ∧
      Lane t B k v (if ok then 0 else n) p j (if ok then 0 else m) ∧ t.mem = s.mem := by
  cases ok with
  | false =>
    have go : Exec w finish s (s.set 5 (.inl m)) 2 :=
      .branch_pos (n := 1) test (exec_wordSub h.todo h.one fit (by omega))
    exact ⟨_,go.within.mono (by decide),⟨⟨h.zero,h.one,h.index,h.unit,h.pot,h.scale,h.four⟩,
      h.levels,h.ptr,rfl,h.tried⟩,rfl⟩
  | true =>
    have go : Exec w finish s ((s.set 5 (.inl 0)).set 3 (.inl 0)) 4 :=
      .branch_neg (n := 2) test (thenDo 1 (exec_word (Nat.two_pow_pos w))
        (exec_word (Nat.two_pow_pos w)))
    exact ⟨_,go.within,⟨⟨h.zero,h.one,h.index,h.unit,h.pot,h.scale,h.four⟩,
      rfl,h.ptr,rfl,h.tried⟩,rfl⟩

def inner : Prog := .loop (belowLength 0 5) (.seq check finish)

theorem stop (w : ℕ) (h : Lane s B k v n p j 0) : Exec w inner s s 2 :=
  .loop_exit ((belowLength_eval (Nat.two_pow_pos w) le_rfl h.zero h.todo).trans (by simp))

end
end MatrixDiscrepancy.StepCount.Halving

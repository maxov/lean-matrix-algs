module
public import Algorithms.Machine.Algebraic.Scan

/-! Counted scan with an early exit. A hit clears the length register.
The invariant before a step may use failure of every earlier test. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w n cost : ℕ} {body : Code (model K less) r} {s : Data (model K less) r}

theorem scanUntil (idx len : Fin r) (fit : n < 2^w) (hit : ℕ → Prop)
    (I : ℕ → Data (model K less) r → Prop)
    (start : I 0 s) (zero : s.regs idx = .inl 0) (limit : s.regs len = .inl n)
    (step : ∀ i d, i < n → (∀ j < i, ¬hit j) → I i d →
      d.regs idx = .inl i → d.regs len = .inl n →
      ∃ e, ExecWithin w body d e cost ∧ I (i+1) e ∧ e.regs idx = .inl (i+1) ∧
        ((hit i ∧ e.regs len = .inl 0) ∨ (¬hit i ∧ e.regs len = .inl n))) :
    ∃ t, ExecWithin w (.loop (belowLength idx len) body) s t (n*(cost+2)+2) ∧
      ((I n t ∧ t.regs len = .inl n ∧ ∀ j < n, ¬hit j) ∨
       ∃ i, i < n ∧ hit i ∧ (∀ j < i, ¬hit j) ∧ I (i+1) t ∧ t.regs len = .inl 0) := by
  let P (i : ℕ) (d : Data (model K less) r) := i ≤ n ∧ I i d ∧ d.regs idx = .inl i ∧
    ((d.regs len = .inl n ∧ ∀ j < i, ¬hit j) ∨
      (d.regs len = .inl 0 ∧ ∃ j, i = j+1 ∧ hit j ∧ ∀ a < j, ¬hit a))
  have init : P 0 s := ⟨Nat.zero_le _,start,zero,.inl ⟨limit,by simp⟩⟩
  obtain ⟨i,t,run,h,exit⟩ := Cslib.Program.ExecWithin.loop_invariant_state
    (I := instructionSet (M := model K less) w r) (t := belowLength idx len) (body := body)
    (T := cost) P (fun i => n-i) (by
      rintro i d ⟨le,inv,cur,(last|last)⟩ guard
      · have lt : i < n := by
          have test := wordLt_eval (le.trans_lt fit) fit cur last.1
          simpa using (Option.some.inj (test.symm.trans guard))
        obtain ⟨e,go,next,ptr,ok⟩ := step i d lt last.2 inv cur last.1
        refine ⟨i+1,e,go,⟨lt,next,ptr,?_⟩,by omega⟩
        rcases ok with ⟨yes,stop⟩|⟨no,more⟩
        · exact .inr ⟨stop,i,rfl,yes,last.2⟩
        refine .inl ⟨more,?_⟩
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h|rfl
        · exact last.2 j h
        exact no
      have test := wordLt_eval (le.trans_lt fit) (Nat.two_pow_pos w) cur last.1
      simp at test
      exact (Bool.false_ne_true (Option.some.inj (test.symm.trans guard))).elim) init (by
      rintro i d ⟨le,_,cur,(last|last)⟩ no
      · have test := wordLt_eval (le.trans_lt fit) fit cur last.1
        change (belowLength idx len).eval w d = some false
        change ¬(belowLength idx len).eval w d = some true at no
        rw [test] at no ⊢
        simpa using no
      simpa using wordLt_eval (le.trans_lt fit) (Nat.two_pow_pos w) cur last.1)
  refine ⟨t,run,?_⟩
  obtain ⟨le,inv,cur,(last|last)⟩ := h
  · have test := wordLt_eval (le.trans_lt fit) fit cur last.1
    have endAt : ¬i < n := by simpa using Option.some.inj (test.symm.trans exit)
    have eq := le.antisymm (Nat.le_of_not_lt endAt)
    subst i
    exact .inl ⟨inv,last⟩
  obtain ⟨stop,j,rfl,yes,prev⟩ := last
  exact .inr ⟨j,le,yes,prev,inv,stop⟩

end RAMLib.Algebraic

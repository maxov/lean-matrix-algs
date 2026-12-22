module
public import Algorithms.Foundations.Probability.Trajectory
public import Algorithms.Machine.Algebraic.Scan
public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.RAM.Invoke

/-! Iterate a fixed routine along a tape. The routine shares the
caller's memory and local registers. One additional register stores
the countdown, so the routine need not save or advance it. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Registers
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w n b : ℕ} {α Ω : Type} {s : Data (model K less) (r+1)}

def play (zero one : Fin r) (body : Code (model K less) r) : Code (model K less) (r+1) :=
  .loop (belowLength (localReg 1 zero) (saved r (0 : Fin 1))) <|
    .seq (rename (localReg 1) body) (.op (.alu .wordSub (saved r (0 : Fin 1))
      ![saved r (0 : Fin 1),localReg 1 one]))

theorem play_spec (zero one : Fin r) (body : Code (model K less) r)
    (step : α → Ω → α) (check : α → Ω → Prop) (P : α → Data (model K less) r → Prop)
    (fixed : ∀ a d, P a d → d.regs zero = .inl 0 ∧ d.regs one = .inl 1)
    (run : ∀ a z d, check a z → P a d → ∃ u, ExecWithin w body d u b ∧ P (step a z) u)
    {a : α} {tape : Fin n → Ω} (ok : SC.During step check n a tape) (fit : n < 2^w)
    (start : P a (view (localReg 1) s)) (count : s.regs (saved r (0 : Fin 1)) = .inl n) :
    ∃ t, ExecWithin w (play zero one body) s t (n*(b+3)+2) ∧
      P (SC.play step n a tape) (view (localReg 1) t) ∧ t.regs (saved r (0 : Fin 1)) = .inl 0 := by
  induction n generalizing a s with
  | zero =>
    have no := wordLt_eval (Nat.two_pow_pos w) fit (idx := localReg 1 zero)
      (s := s) (fixed _ _ start).1 count
    rw [Nat.zero_mul,Nat.zero_add]
    exact ⟨s,.loop_exit (no.trans (by simp)),start,count⟩
  | succ n ih =>
    have yes := wordLt_eval (Nat.two_pow_pos w) fit (idx := localReg 1 zero)
      (s := s) (fixed _ _ start).1 count
    obtain ⟨d,first,next⟩ := run a (tape 0) _ ok.1 start
    obtain ⟨u,call,eq,keep⟩ := invokeWithin (Nat.le_add_right r 1) first
    change view (localReg 1) u = d at eq
    subst d
    let j := saved r (0 : Fin 1)
    have dec := exec_wordSub (dst := j) (b := localReg 1 one) (j := 1)
      ((keep j (by exact Nat.le_add_right ..)).trans count) (fixed _ _ next).2 fit (by omega)
    let v := u.set j (.inl n)
    have same : view (localReg 1) v = view (localReg 1) u := by
      have reg : v.regs ∘ localReg 1 = u.regs ∘ localReg 1 :=
        funext fun i => Function.update_of_ne (separate i (0 : Fin 1)) _ _
      exact congrArg (fun f => Data.mk f u.mem) reg
    obtain ⟨t,rest,out,last⟩ := ih (s := v) ok.2 (by omega)
      (by rw [same]; exact next) (by simp [v,j,Data.set])
    have iter := Cslib.Program.ExecWithin.loop_iter (yes.trans (by simp)) (call.seq dec.within) rest
    exact ⟨t,iter.mono (by rw [Nat.succ_mul]; omega),out,last⟩

end RAMLib.Algebraic

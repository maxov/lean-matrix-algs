module
import Algorithms.Machine.Algebraic.Exchange.Invoke

/-! Read from a borrowed cell, clear it and return its original value
in the adjacent local output. The load overwrites the address. -/
noncomputable section
namespace RAMLib.Algebraic.Exchange.Tests
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

private def code : Code real 3 :=
  .seq (.op (.load 0 0)) (.seq (.op (.store 2 2)) (.op (.store 1 0)))

example (s : Data real 11) (base : s.regs 0 = .inl 7) (mem : s.regs 1 = .inl 10)
    (log : s.regs 6 = .inl 14) (one : s.regs 7 = .inl 1) (start : s.regs 8 = .inl 14)
    (len : s.regs 9 = .inl 1) (zero : s.mem 7 = .inl 0) (idx : s.mem 8 = .inl 1)
    (nil : s.mem 9 = .inl 0) (old : s.mem 25 = .inl 3) :
    ∃ t, ExecWithin (M := real) 5 (call (Function.Embedding.refl _) 7 25 1 code) s t 2064 ∧
      t.mem 10 = s.mem 10 ∧ t.mem 11 = .inl 3 ∧ t.mem 20 = s.mem 20 ∧ t.mem 25 = .inl 3 := by
  let x : Data real 3 := Spill.state 3 7 (memory 10 25 1 s.mem)
  let y := x.set 0 (.inl 3)
  let z := y.write 0 (y.regs 2)
  have read : Exec (M := real) 2 (.op (.load 0 0)) x y 1 :=
    exec_read (a := 0) zero old (by decide) rfl
  have first : address 2 (y.regs 2) = some 0 := by
    change address 2 (s.mem 9) = _
    rw [nil]
    rfl
  have second : address 2 (z.regs 1) = some 1 := by
    change address 2 (s.mem 8) = _
    rw [idx]
    rfl
  have ok : admissible 2 (y.regs 2) = true := by
    change admissible 2 (s.mem 9) = _
    rw [nil]
    rfl
  have run : ExecWithin (M := real) 2 code x (z.write 1 (z.regs 0)) 3 :=
    ⟨3,le_rfl,read.seq ((Exec.store (x := y) (addr := 2) (src := 2) first ok).seq
         (Exec.store (x := z) (addr := 1) (src := 0) second rfl))⟩
  obtain ⟨t,go,out,_⟩ := invoke (d := s) (r := 3) (w := 2) (n := 3) (q := 25)
    (v := 5) (p := 7) (k := 1) (Function.Embedding.refl _) (by decide) (by decide) (by decide)
    base mem log one start len (by
      intro i hi
      obtain rfl : i = 0 := by omega
      rw [Nat.add_zero,old]
      rfl) run
  refine ⟨t,go,out.keep 10 (by decide),(out.data 1 le_rfl (by decide)).trans ?_,
    out.keep 20 (by decide),(out.keep 25 (by decide)).trans old⟩
  simp only [Data.write,Function.update_self]
  rfl

end RAMLib.Algebraic.Exchange.Tests

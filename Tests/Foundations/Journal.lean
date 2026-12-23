module
import Computation.Storage.Journal.Invoke

/-! Overwrite cell zero twice, with the address as the first source.
The adjacent unprotected cell keeps its new value. -/
noncomputable section
namespace RAMLib.Algebraic.Journal.Tests
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

private def code : Code real 3 :=
  .seq (.op (.store 0 0)) (.seq (.op (.store 0 2)) (.op (.store 1 2)))

private theorem rollback_twice (s : Data real 10) (base : s.regs 0 = .inl 7) (mem : s.regs 1 = .inl 10)
    (log : s.regs 6 = .inl 14) (one : s.regs 7 = .inl 1) (start : s.regs 8 = .inl 14)
    (len : s.regs 9 = .inl 1) (zero : s.mem 7 = .inl 0) (idx : s.mem 8 = .inl 1)
    (val : s.mem 9 = .inl 2) (old : s.mem 10 = .inl 3) :
    ∃ t, ExecWithin (M := real) 5 (call (Function.Embedding.refl _) code) s t 86 ∧
      t.mem 10 = .inl 3 ∧ t.mem 11 = .inl 2 ∧ t.mem 20 = s.mem 20 := by
  let x : Data real 3 := Spill.state 3 7 s.mem
  let y := x.write 0 (x.regs 0)
  let z := y.write 0 (y.regs 2)
  have first : address 2 (x.regs 0) = some 0 := by
    change address 2 (s.mem 7) = _
    rw [zero]
    rfl
  have second : address 2 (z.regs 1) = some 1 := by
    change address 2 (s.mem 8) = _
    rw [idx]
    rfl
  have ok : admissible 2 (y.regs 2) = true := by
    change admissible 2 (s.mem 9) = _
    rw [val]
    rfl
  have run : ExecWithin (M := real) 2 code x (z.write 1 (z.regs 2)) 3 :=
    ⟨3,le_rfl,(Exec.store (addr := 0) (src := 0) first
      (by change admissible 2 (s.mem 7) = _; rw [zero]; rfl)).seq
        ((Exec.store (x := y) (addr := 0) (src := 2) first ok).seq
         (Exec.store (x := z) (addr := 1) (src := 2) second ok))⟩
  obtain ⟨t,go,out,_⟩ := invoke (d := s) (r := 3) (w := 2) (cap := 3) (v := 5) (p := 7) (k := 1)
    (Function.Embedding.refl _) (by decide) (by decide) base mem log one start len
    (by
      intro i hi
      obtain rfl : i = 0 := by omega
      change admissible 5 (s.mem 10) = _
      rw [old]
      rfl) run
  refine ⟨t,go,(out.restored 0 (by decide)).trans old,(out.data 1 le_rfl (by decide)).trans ?_,
    out.keep 20 (by decide)⟩
  simp only [Data.write,Function.update_self]
  exact val

end RAMLib.Algebraic.Journal.Tests

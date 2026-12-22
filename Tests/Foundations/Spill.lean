module
import Algorithms.Machine.Algebraic.Spill.Invoke

/-! A large subroutine on a small register file. The load overwrites
its own address register and touches the final source memory cell. -/
noncomputable section
namespace RAMLib.Algebraic.Spill.Tests
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

private def code : Code real 88 := .seq (.op (.store 87 86)) (.op (.load 87 87))

example (s : Data real 6) (base : s.regs 0 = .inl 7) (mem : s.regs 1 = .inl 95)
    (index : s.mem 94 = .inl 7) (value : s.mem 93 = .inl 5) :
    ∃ t, ExecWithin (M := real) 7 (compiler.compile code) s t 20 ∧ t.mem 94 = .inl 5 ∧
      t.mem 102 = .inl 5 ∧ t.mem 6 = s.mem 6 ∧ t.mem 103 = s.mem 103 := by
  let x : Data real 88 := state 88 7 s.mem
  have i : x.regs 87 = .inl 7 := index
  have a : x.regs 86 = .inl 5 := value
  have e : Exec (M := real) 3 code x ((x.write 7 (.inl 5)).set 87 (.inl 5)) 2 := by
    have put : Exec (M := real) 3 (.op (.store 87 86)) x (x.write 7 (.inl 5)) 1 := by
      apply Cslib.Program.Exec.op
      change (Op.store (M := real) 87 86).eval (3 : ℕ) x = _
      rw [Op.eval,i,a]
      rfl
    exact put.seq (exec_read (s := x.write 7 (.inl 5)) (addr := 87) (a := 7) i (by simp [Data.write]) (by decide) rfl)
  have h : Holds 3 7 7 s.mem x s :=
    ⟨by decide,base,mem,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨t,go,out⟩ := run h (show ExecWithin (M := real) 3 code x _ 2 from ⟨2,le_rfl,e⟩)
  refine ⟨t,go,?_,?_,out.keep 6 (by decide),out.keep 103 (by decide)⟩
  · exact out.slots 87
  exact (out.data 7 (by decide)).trans (by simp [Data.set,Data.write])

end RAMLib.Algebraic.Spill.Tests

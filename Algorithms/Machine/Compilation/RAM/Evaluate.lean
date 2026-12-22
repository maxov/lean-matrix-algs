import Algorithms.Machine.Compilation.RAM.Instruction

/-! Compiler correctness on Frontier's successful steps. Width,
tag checks and defined division are consequences of success. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r w : ℕ}

theorem update_eq {s : Store} {t : Data M r} (o : DataOp r)
    (h : o.eval w (decode s) = some t) : decode (update o s) = t := by
  cases o with
  | const d c =>
    change (constant (K := ℚ) c).bind ((decode s).put w d) = _ at h
    rw [val_literal,Option.bind_some] at h
    exact of_put h
  | copy d a => exact of_move (w := w) (d := d) (x := reg a s) h
  | alu o d a =>
    rw [Cslib.GenericRAM.Op.eval] at h
    obtain ⟨v,hv,pr⟩ := Option.bind_eq_some_iff.mp h
    simp only [M,ordered,model] at hv
    split at hv
    · let x := fun i => reg (a i) s
      have eq := scalar_eq o x (v := v) hv
      rw [← eq] at pr
      exact of_put pr
    contradiction
  | load d a =>
    rw [Cslib.GenericRAM.Op.eval] at h
    obtain ⟨i,hi,pr⟩ := Option.bind_eq_some_iff.mp h
    have eq := address_eq (w := w) (x := reg a s) hi
    rw [update,eq]
    exact of_move (w := w) (x := read s.2 i) (d := d) pr
  | store a b =>
    rw [Cslib.GenericRAM.Op.eval] at h
    obtain ⟨i,hi,pr⟩ := Option.bind_eq_some_iff.mp h
    have eq := address_eq (w := w) (x := reg a s) hi
    rw [update,eq,decode_write]
    split at pr <;> first | exact Option.some.inj pr | contradiction

end
end BitComplexity.Wire.RAM

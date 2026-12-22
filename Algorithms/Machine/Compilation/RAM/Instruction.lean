import Algorithms.Machine.Compilation.RAM.DataCode

/-! Lower one Frontier data instruction directly to the routines
on the two dictionaries. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r w : ℕ}

abbrev DataOp (r : ℕ) := Cslib.GenericRAM.Op M r

def update : DataOp r → Store → Store
  | .const d c, s => set s d.val (literal c)
  | .copy d a, s => set s d.val (reg a s)
  | .alu o d a, s =>
    set s d.val (scalar o (reg (a (first o)) s) (reg (a (second o)) s))
  | .load d a, s => set s d.val (read s.2 (reg a s).2.1)
  | .store a b, s => write s (reg a s).2.1 (reg b s)

def updateCode : (o : DataOp r) → Proc (update o)
  | .const d c => setCode d (Proc.const Store (literal c))
  | .copy d a => setCode d (regCode a)
  | .alu o d a =>
    setCode d (scalarCode (regCode (a (first o))) (regCode (a (second o))) o)
  | .load d a => setCode d (loadCode (getN (regCode a)))
  | .store a b => writeCode (getN (regCode a)) (regCode b)

theorem of_put {d : Fin r} {s : Store} {t : Data M r} {x : Cell}
    (h : (decode s).put w d (val x) = some t) :
    decode (set s d.val x) = t := by
  rw [decode_set]
  unfold Data.put at h
  split at h <;> first | exact Option.some.inj h | contradiction

theorem of_move {d : Fin r} {s : Store} {t : Data M r} {x : Cell}
    (h : (decode s).move w d (val x) = some t) :
    decode (set s d.val x) = t :=
  of_put (w := w) h

end
end BitComplexity.Wire.RAM

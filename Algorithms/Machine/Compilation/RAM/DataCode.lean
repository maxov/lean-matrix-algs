import Algorithms.Machine.Compilation.RAM.Dictionary

/-! Binary tape routines for reading and extending the two
dictionaries. No bound on the number of historical writes is required. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r w : ℕ}

open Proc

variable {a : Store → ℕ} {v : Store → Cell}

def reg (i : Fin r) (s : Store) := read s.1 i.val
def regCode (i : Fin r) : Proc (reg i) :=
  ((const Store i.val).pair (fst _ _)).thenDo fetch

def loadCode (p : Proc a) : Proc (fun s => read s.2 (a s)) :=
  (p.pair (snd _ _)).thenDo fetch

def setCode (i : Fin r) (p : Proc v) : Proc (fun s => set s i.val (v s)) :=
  ((((const Store i.val).pair p).pair (fst _ _)).thenDo (cons _)).pair (snd _ _)

def writeCode (p : Proc a) (q : Proc v) : Proc (fun s => write s (a s) (v s)) :=
  (fst _ _).pair (((p.pair q).pair (snd _ _)).thenDo (cons _))

theorem address_eq {x : Cell} {i : ℕ} (h : address w (val x) = some i) :
    x.2.1 = i := by
  cases eq : val x with
  | inr => rw [eq] at h; contradiction
  | inl j =>
    rw [eq,address] at h
    split at h <;> first | exact (word_eq eq).trans (Option.some.inj h) | contradiction

end
end BitComplexity.Wire.RAM

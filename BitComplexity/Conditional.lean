import BitComplexity.Evaluate

/-! The conditional-jump decision reads the same register file as
the data operations. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r w : ℕ}

def test : Cond M r → Store → Bool
  | .test f a, s => compare f (reg (a 0) s) (reg (a 1) s)

def testCode : (c : Cond M r) → Proc (test c)
  | .test f a => compareCode (regCode (a 0)) (regCode (a 1)) f

theorem test_eq {s : Store} {b : Bool} (c : Cond M r)
    (h : c.eval w (decode s) = some b) : test c s = b := by
  cases c with
  | test f a =>
    simp only [Cond.eval,M,ordered,model] at h
    split at h
    · exact compare_eq f (fun i => reg (a i) s) h
    contradiction

example (l : Table) (i : ℕ) (x y : Cell) :
    read ((i,x)::(i,y)::l) i = x := by simp [read]

example (i : ℕ) : val (read [] i) = .inl 0 := rfl

end
end BitComplexity.Wire.RAM

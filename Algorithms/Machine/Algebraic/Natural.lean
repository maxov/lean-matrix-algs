module
public import Algorithms.Machine.Algebraic.Arithmetic

/-! Load a fitting natural parameter into a field register. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w n : ℕ} {s : Data (model K less) r} {dst : Fin r}

def natural (dst : Fin r) (n : ℕ) : Code (model K less) r :=
  .seq (.op (.const dst (.word n))) (.op (.alu .toField dst ![dst]))

theorem exec_natural (fit : n < 2^w) :
    Exec w (natural dst n) s (s.set dst (.inr (n:K))) 2 := by
  have run := (exec_word (s := s) (dst := dst) fit).seq
    (exec_toField (dst := dst) (a := dst) (by simp [Data.set]) fit)
  simpa [natural,Data.set] using run

end RAMLib.Algebraic

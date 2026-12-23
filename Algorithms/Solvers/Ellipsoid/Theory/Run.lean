module

public import Algorithms.Solvers.Ellipsoid.Theory.Grid
public import Algorithms.Solvers.Ellipsoid.Theory.Geometry

/-! Executable rational iteration. Success always names an accepted
center. Completeness requires a quantitative interior guarantee. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
open Matrix
variable {d : ℕ}

def State.step (e : State d) (a : Fin d → ℚ) : State d :=
  let g := direction (a ᵥ* e.factor)
  ⟨e.center - rate d • (e.factor *ᵥ g), e.factor * shape (rate d) g⟩

def run (oracle : Oracle d) : ℕ → State d → Option (Fin d → ℚ)
  | 0, _ => none
  | k+1, e => match oracle e.center with
    | none => some e.center
    | some a => run oracle k (e.step a)

def solve (oracle : Oracle d) (R : ℚ) (N : ℕ) : Option (Fin d → ℚ) :=
  run oracle N (initial d R)

theorem run_sound {oracle : Oracle d} {N : ℕ} {e : State d} {c : Fin d → ℚ}
    (ok : run oracle N e = some c) : oracle c = none := by
  induction N generalizing e with
  | zero => simp [run] at ok
  | succ n ih =>
    rw [run] at ok
    split at ok
    · cases ok
      assumption
    · exact ih ok

theorem solve_sound {oracle : Oracle d} {R : ℚ} {N : ℕ} {c : Fin d → ℚ}
    (ok : solve oracle R N = some c) : oracle c = none := run_sound ok

end MatrixAlgorithms.Ellipsoid

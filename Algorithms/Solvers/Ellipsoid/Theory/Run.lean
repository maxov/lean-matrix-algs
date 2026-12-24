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

/-- Materialize each state once in compiled code. Otherwise a coordinate
lookup can recursively evaluate the entire history of earlier factors. -/
@[noinline] def State.fromRows (c : Vector ℚ d) (F : Vector (Vector ℚ d) d) : State d :=
  ⟨fun i => c.get i, Matrix.of fun i j => (F.get i).get j⟩

def State.storedStep (e : State d) (a : Fin d → ℚ) : State d :=
  let g := Vector.ofFn (direction (a ᵥ* e.factor))
  let F := e.factor * shape (rate d) g.get
  fromRows (Vector.ofFn (e.center - rate d • (e.factor *ᵥ g.get)))
    (Vector.ofFn fun i => Vector.ofFn (F i))

@[csimp] theorem State.step_eq_storedStep : @State.step = @State.storedStep := by
  funext d e a
  have eq {α : Type} (f : Fin d → α) : (Vector.ofFn f).get = f := by
    funext i
    simp [Vector.get]
  simp only [State.step,State.storedStep,State.fromRows,eq]
  rfl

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

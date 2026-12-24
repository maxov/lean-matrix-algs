module

public import Algorithms.Solvers.Ellipsoid.Theory.Run

/-! Maximize a rational linear objective by continuing from every
accepted center with a cut in the objective direction. Equal scores
preserve the earlier witness. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
variable {d : ℕ}

def improve (p : Fin d → ℚ) (best : Option (Fin d → ℚ)) (x : Fin d → ℚ) :=
  match best with
  | none => some x
  | some y => if p ⬝ᵥ y < p ⬝ᵥ x then some x else some y

def optimizeFrom (oracle : Oracle d) (p : Fin d → ℚ) :
    ℕ → State d → Option (Fin d → ℚ) → Option (Fin d → ℚ)
  | 0, _, best => best
  | k+1, e, best => match oracle e.center with
    | some a => optimizeFrom oracle p k (e.step a) best
    | none => optimizeFrom oracle p k (e.step (-p)) (improve p best e.center)

def optimize (oracle : Oracle d) (p : Fin d → ℚ) (R : ℚ) (N : ℕ) :=
  optimizeFrom oracle p N (initial d R) none

theorem optimizeFrom_sound {oracle : Oracle d} {p : Fin d → ℚ} {N : ℕ} {e : State d}
    {best : Option (Fin d → ℚ)} {c : Fin d → ℚ}
    (ok : optimizeFrom oracle p N e best = some c) : best = some c ∨ oracle c = none := by
  induction N generalizing e best with
  | zero => exact Or.inl ok
  | succ n ih =>
    rw [optimizeFrom] at ok
    cases cut : oracle e.center with
    | some a => exact ih (by simpa [cut] using ok : optimizeFrom oracle p n (e.step a) best = some c)
    | none =>
      rw [cut] at ok
      rcases ih ok with improved | done
      · unfold improve at improved
        split at improved
        · cases improved
          exact Or.inr cut
        · split at improved
          · cases improved
            exact Or.inr cut
          · exact Or.inl improved
      · exact Or.inr done

theorem optimize_sound {oracle : Oracle d} {p : Fin d → ℚ} {R : ℚ} {N : ℕ}
    {c : Fin d → ℚ} (ok : optimize oracle p R N = some c) : oracle c = none :=
  (optimizeFrom_sound ok).resolve_left (by simp)

end MatrixAlgorithms.Ellipsoid

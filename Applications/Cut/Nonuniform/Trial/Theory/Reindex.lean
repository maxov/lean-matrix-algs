import Applications.Cut.Nonuniform.Radius.Theory.Selection
import Applications.Cut.Nonuniform.Rounding.Theory.Tape

/-! The tape bijection uses the increasing order on the finite set of
scales. Reindex the projection in that order, preserving every outcome. -/
namespace SC.TrialRAM
open Finset

variable {n m : ℕ} {d : Fin n → Fin n → ℚ}

abbrev Index (d : Fin n → Fin n → ℚ) := Fin (rationalScales d).card

def term (d : Fin n → Fin n → ℚ) (v : Fin n → ℚ) (σ : Index d → Bool)
    (x : Fin n) (u : Index d) :=
  let r := Radii.atRank d u
  rationalSign (σ u)*scaleWeight r * fastScore d r (mesh d r) v x

def score (d : Fin n → Fin n → ℚ) (v : Fin n → ℚ) (σ : Index d → Bool) (x : Fin n) :=
  ∑ u, term d v σ x u

theorem score_eq (V : Fin n → Fin m → ℚ) (a : Seed V) :
    score (distances V) (fun x => rationalProj (V x) a.1)
      (a.2 ∘ ((rationalScales (distances V)).orderIsoOfFin rfl)) = fastSampler V a := by
  funext x
  apply Fintype.sum_equiv ((rationalScales (distances V)).orderIsoOfFin rfl).toEquiv
  intro u
  unfold term
  rw [mul_assoc]
  rfl

def first (G : Fin n → Fin n → ℚ) (w : Fin (tapeLength G) → Bool) (u : Fin (factor G).1) :=
  w (Fin.castAdd (rationalScales (distances (factor G).2)).card u)

def second (G : Fin n → Fin n → ℚ) (w : Fin (tapeLength G) → Bool)
    (u : Index (distances (factor G).2)) := w (Fin.natAdd (factor G).1 u)

theorem unpack_first (G : Fin n → Fin n → ℚ) (w : Fin (tapeLength G) → Bool) :
    (unpack G w).1 = first G w := rfl

theorem unpack_second (G : Fin n → Fin n → ℚ) (w : Fin (tapeLength G) → Bool) :
    (unpack G w).2 ∘ ((rationalScales (distances (factor G).2)).orderIsoOfFin rfl) =
      second G w := by
  funext u
  let f := (rationalScales (distances (factor G).2)).orderIsoOfFin rfl
  change w (Fin.natAdd (factor G).1 (f.symm (f u))) = _
  rw [f.symm_apply_apply]
  rfl

theorem from_tape (G : Fin n → Fin n → ℚ) (w : Fin (tapeLength G) → Bool) :
    score (distances (factor G).2) (fun x => rationalProj ((factor G).2 x) (first G w))
      (second G w) = fastSampler (factor G).2 (unpack G w) := by
  rw [← unpack_first,← unpack_second,score_eq]

end SC.TrialRAM

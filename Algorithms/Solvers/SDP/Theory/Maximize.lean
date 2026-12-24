import Algorithms.Solvers.SDP.Theory.Find
import Algorithms.Solvers.Ellipsoid.Theory.Maximize

/-! Linear optimization over rational affine matrix inequalities.
Only bounds on the outer and inner Euclidean radii are supplied.
A real interior witness need not be computed or encoded. -/
namespace MatrixAlgorithms.SDP.System
open Ellipsoid
variable {d : ℕ} {L : System d} {B ρ ε r : ℚ} {c z : Fin d → ℚ}

def maximize (L : System d) (c : Fin d → ℚ) (B ρ ε : ℚ) : Option (Fin d → ℚ) :=
  Ellipsoid.maximize (oracle L) c B ρ ε

theorem maximize_sound (h : maximize L c B ρ ε = some z) :
    Feasible L (embed z) := (accepted L z).mp (optimize_sound h)

theorem feasible_convex (L : System d) : Convex ℝ {x | Feasible L x} := by
  intro x hx y hy a b ha hb sum A hA
  have h := ((A.pencil.margin_zero).mpr (hx A hA)).mix
    ((A.pencil.margin_zero).mpr (hy A hA)) ha hb sum
  simpa only [mul_zero,add_zero,Pencil.margin_zero] using h

theorem maximize_complete (L : System d) (c : Fin d → ℚ) (bp : 0 < B)
    (rp : 0 < ρ) (ep : 0 < ε) (outer : OuterBound (Feasible L) B)
    {v : Fin d → ℝ} (inside : Inner (Feasible L) ρ v) :
    ∃ z, maximize L c B ρ ε = some z ∧ Feasible L (embed z) ∧
      ∀ x, Feasible L x → embed c ⬝ᵥ x ≤ embed c ⬝ᵥ embed z + ε :=
  Ellipsoid.maximize_complete (oracle L) c bp rp ep (feasible_convex L) outer
    (separates L) (fun z => (accepted L z).mp) inside

theorem maximize_margin (L : System d) (c : Fin d → ℚ) (bp : 0 < B)
    (rp : 0 < r) (ep : 0 < ε) (outer : OuterBound (Feasible L) B)
    {v : Fin d → ℝ} (inside : Margin L r v) :
    ∃ z, maximize L c B (r/weight L) ε = some z ∧ Feasible L (embed z) ∧
      ∀ x, Feasible L x → embed c ⬝ᵥ x ≤ embed c ⬝ᵥ embed z + ε := by
  apply maximize_complete L c bp (div_pos rp (weight_pos L)) ep outer (v := v)
  intro x hx
  exact inside.ball (Rat.cast_pos.mpr rp) (by simpa using hx)

end MatrixAlgorithms.SDP.System

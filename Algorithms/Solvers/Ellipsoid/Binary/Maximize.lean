import Algorithms.Solvers.Ellipsoid.Theory.Maximize
import Algorithms.Solvers.Ellipsoid.Binary.Normal
import Algorithms.Solvers.Ellipsoid.Binary.Optimize
import Algorithms.Solvers.Ellipsoid.Binary.Scale

/-! Uniform binary implementation of the exact-feasibility optimizer
for any polynomial-time separation oracle. The iteration count is
computed from the objective and the three rational parameters. -/
namespace MatrixAlgorithms.Ellipsoid.Binary
open Turing.MultiTapeTM

attribute [local irreducible] encRat
variable {α : Type} {e : α ↪ List Bool} {d : α → ℕ}
  {o : ∀ x, Oracle (d x)} {B ρ ε : α → ℚ}

private theorem budget_polyTime {p : α → ℚ}
    (hd : ComputableInPolyTime d e encUnary)
    (hp : ComputableInPolyTime p e encRat)
    (hB : ComputableInPolyTime B e encRat) (hρ : ComputableInPolyTime ρ e encRat)
    (hε : ComputableInPolyTime ε e encRat) :
    ComputableInPolyTime (fun x =>
      if d x = 0 then 1 else Ellipsoid.iterations (d x)
        (Ellipsoid.scaleBits (B x) ((ε x / (ε x + 2 * B x * (((d x : ℚ) + 1) * p x))) * ρ x)))
      e encUnary := by
  polytime

/-- Optimize a computed linear functional over a convex body given by a separator. -/
theorem maximize_polyTime {c : ∀ x, Fin (d x) → ℚ}
    (hd : ComputableInPolyTime d e encUnary)
    (ho : OraclePolyTime o e)
    (hc : ComputableInPolyTime (fun x => List.ofFn (c x)) e (encList encRat))
    (hB : ComputableInPolyTime B e encRat) (hρ : ComputableInPolyTime ρ e encRat)
    (hε : ComputableInPolyTime ε e encRat) :
    ComputableInPolyTime
      (fun x => (Ellipsoid.maximize (o x) (c x) (B x) (ρ x) (ε x)).map List.ofFn)
      e (encSilentOption (encList encRat)) :=
  optimize_polyTime hd hc hB
    (budget_polyTime hd (maximum_polyTime hc) hB hρ hε) ho

/-- Uniform in the objective, for use by other optimization routines. -/
theorem OraclePolyTime.maximize (ho : OraclePolyTime o e)
    (hd : ComputableInPolyTime d e encUnary)
    (hB : ComputableInPolyTime B e encRat) (hρ : ComputableInPolyTime ρ e encRat)
    (hε : ComputableInPolyTime ε e encRat) :
    OraclePolyTime (d := d)
      (fun x c => Ellipsoid.maximize (o x) c (B x) (ρ x) (ε x)) e := by
  have hf := ComputableInPolyTime.fst e (encList encRat)
  apply OraclePolyTime.of_argument
  exact maximize_polyTime (c := argument d) (hd.comp hf) (ho.comp hf)
    (argument_polyTime hd) (hB.comp hf) (hρ.comp hf) (hε.comp hf)

end MatrixAlgorithms.Ellipsoid.Binary

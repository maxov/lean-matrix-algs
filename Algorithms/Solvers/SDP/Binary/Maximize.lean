import Algorithms.Solvers.SDP.Binary.Find
import Algorithms.Solvers.SDP.Theory.Maximize
import Algorithms.Solvers.Ellipsoid.Binary.Normal
import Algorithms.Solvers.Ellipsoid.Binary.Optimize

/-! Binary complexity of linear optimization over affine matrix inequalities.
The iteration count depends on the query objective and is computed afresh
for each call. The unknown center of an interior ball is never an input. -/
namespace MatrixAlgorithms.SDP.Binary

open Turing.MultiTapeTM

section Complexity
attribute [local irreducible] encRat
variable {α : Type} {e : α ↪ List Bool} {d : α → ℕ}
  {L : ∀ x, System (d x)} {B ρ ε : α → ℚ}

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

/-- Optimize a computed linear functional over a computed system. -/
theorem maximize_polyTime {c : ∀ x, Fin (d x) → ℚ}
    (hd : ComputableInPolyTime d e encUnary)
    (hL : ComputableInPolyTime (fun x => blocks (L x)) e (encList encData))
    (hc : ComputableInPolyTime (fun x => List.ofFn (c x)) e (encList encRat))
    (hB : ComputableInPolyTime B e encRat) (hρ : ComputableInPolyTime ρ e encRat)
    (hε : ComputableInPolyTime ε e encRat) :
    ComputableInPolyTime
      (fun x => (System.maximize (L x) (c x) (B x) (ρ x) (ε x)).map List.ofFn)
      e (encSilentOption (encList encRat)) :=
  Ellipsoid.Binary.optimize_polyTime hd hc hB
    (budget_polyTime hd (Ellipsoid.Binary.maximum_polyTime hc) hB hρ hε) (oracle_polyTime hL)

/-- Uniform in the objective, for use by other optimization routines. -/
theorem maximize_oracle_polyTime (hd : ComputableInPolyTime d e encUnary)
    (hL : ComputableInPolyTime (fun x => blocks (L x)) e (encList encData))
    (hB : ComputableInPolyTime B e encRat) (hρ : ComputableInPolyTime ρ e encRat)
    (hε : ComputableInPolyTime ε e encRat) :
    Ellipsoid.Binary.OraclePolyTime (d := d)
      (fun x c => System.maximize (L x) c (B x) (ρ x) (ε x)) e := by
  have hf := ComputableInPolyTime.fst e (encList encRat)
  apply Ellipsoid.Binary.OraclePolyTime.of_argument
  exact maximize_polyTime (c := Ellipsoid.Binary.argument d) (hd.comp hf) (hL.comp hf)
    (Ellipsoid.Binary.argument_polyTime hd) (hB.comp hf) (hρ.comp hf) (hε.comp hf)

end Complexity

/-- Standalone optimization with the system, bounds and accuracy encoded
as data, and an arbitrary objective on the query tape. -/
theorem encoded_maximize_polyTime :
    Ellipsoid.Binary.OraclePolyTime (d := fun x : Input × ℚ × ℚ × ℚ => x.1.1)
      (fun x c => System.maximize x.1.2 c x.2.1 x.2.2.1 x.2.2.2)
      (encProd enc (encProd encRat (encProd encRat encRat))) := by
  have hf := ComputableInPolyTime.fst enc (encProd encRat (encProd encRat encRat))
  exact maximize_oracle_polyTime (α := Input × ℚ × ℚ × ℚ)
    (e := encProd enc (encProd encRat (encProd encRat encRat)))
    (d := fun x => x.1.1) (L := fun x => x.1.2)
    (B := fun x => x.2.1) (ρ := fun x => x.2.2.1) (ε := fun x => x.2.2.2)
    (dim_polyTime.comp hf) (blocks_polyTime.comp hf) (by polytime) (by polytime) (by polytime)

end MatrixAlgorithms.SDP.Binary

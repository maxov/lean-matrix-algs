import Algorithms.Solvers.Ellipsoid.Theory.Grid
import Algorithms.Matrix.Rational.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt

/-! The cut direction uses exact integer square roots of binary naturals. -/
namespace MatrixAlgorithms.Ellipsoid.Binary

open Turing.MultiTapeTM MatrixAlgorithms.Rational.Binary
variable {d : ℕ}

/-- Round the input direction at the prescribed resolution, computing its squared
norm once. A zero vector is retained at its original length. -/
def rounded (r : List ℚ) : List ℚ :=
  let s := dot r r
  let L := mesh r.length
  if s = 0 then List.replicate r.length 0
  else r.map fun x => (signedTick L s x : ℚ) / (L : ℚ)

@[simp] theorem rounded_ofFn (r : Fin d → ℚ) :
    rounded (List.ofFn r) = List.ofFn (direction r) := by
  simp only [rounded, dot_ofFn, List.length_ofFn, direction]
  split
  · exact List.ext_getElem (by simp) (by simp)
  · rw [List.map_ofFn]
    rfl

section
attribute [local irreducible] encRat encNat encUnary encIntBin

variable {α : Type} {enc : α ↪ List Bool}

@[local fun_prop] private theorem natFloor_polyTime :
    ComputableInPolyTime (fun x : ℚ => ⌊x⌋₊) encRat encNat :=
  ComputableInPolyTime.intBin_toNat.comp ComputableInPolyTime.rat_floor

@[fun_prop] theorem mesh_polyTime : ComputableInPolyTime mesh encUnary encNat :=
  ComputableInPolyTime.unary_to_binary.comp
    (show ComputableInPolyTime mesh encUnary encUnary by polytime [mesh, denominator])

@[fun_prop] theorem rate_polyTime : ComputableInPolyTime rate encUnary encRat := by
  have ha : ComputableInPolyTime denominator encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (show ComputableInPolyTime denominator encUnary encUnary by polytime [denominator])
  polytime [rate]

@[fun_prop] theorem signedTick_polyTime {L : α → ℕ} {s v : α → ℚ}
    (hL : ComputableInPolyTime L enc encNat)
    (hs : ComputableInPolyTime s enc encRat)
    (hv : ComputableInPolyTime v enc encRat) :
    ComputableInPolyTime (fun a => signedTick (L a) (s a) (v a)) enc encIntBin := by
  polytime [signedTick, tick]

@[fun_prop] theorem rounded_polyTime :
    ComputableInPolyTime rounded (encList encRat) (encList encRat) := by
  polytime [rounded]

end
end MatrixAlgorithms.Ellipsoid.Binary

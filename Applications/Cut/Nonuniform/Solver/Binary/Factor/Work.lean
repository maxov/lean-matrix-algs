import Applications.Cut.Nonuniform.Solver.Binary.Factor.Size

/-! Polynomial binary time for exact rational Gram factorization. No
height input is needed. The machine works on arbitrary tables and the
identification with SC.factor uses only symmetry of the input. -/
namespace SC.Solver
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

namespace Factor
open MatrixAlgorithms.PSD.Binary
attribute [local irreducible] RatTable.enc encRat

private theorem step_polyTime :
    ComputableInPolyTime (fun p : (ℕ × State) × ℕ => step p.1.2 p.2)
      (encProd (encProd encUnary encState) encUnary) encState := by
  polytime [step,encState,encPivot]

@[fun_prop] theorem run_polyTime :
    ComputableInPolyTime run RatTable.enc encState :=
  (ComputableInPolyTime.foldlWith_spec
    (encIn := RatTable.enc) (encP := encUnary) (encA := encUnary) (encB := encState)
    (par := fun _ => 0) (list := fun T => List.range T.numRows)
    (init := fun T => (initial T,[])) (step := fun _ => step)
    (.const _) (by polytime) (by polytime [encState,encPivot]) step_polyTime
    Safe safe_start (fun _ _ _ a pre h => h.next a pre) budget_poly
    (fun _ _ _ pre h => h.length pre)).1

variable {α : Type} {e : α ↪ List Bool} {i : α → ℕ}

@[local fun_prop] private theorem piece_polyTime {p : α → Pivot}
    (hi : ComputableInPolyTime i e encUnary) (hp : ComputableInPolyTime p e encPivot) :
    ComputableInPolyTime (fun a => piece (i a) (p a)) e (encList encRat) := by
  polytime [piece]

@[local fun_prop] private theorem row_polyTime {s : α → List Pivot}
    (hs : ComputableInPolyTime s e (encList encPivot)) (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => row (s a) (i a)) e (encList encRat) := by
  polytime [row]

theorem compute_polyTime :
    ComputableInPolyTime compute RatTable.enc RatTable.enc := by
  polytime [compute]

end Factor

/-- One matrix row for each vertex, one column for each factor coordinate.
All elimination steps, reciprocal digit expansions and writes are charged. -/
theorem factor_polyTime {α : Type} {e : α ↪ List Bool} {n : α → ℕ}
    {G : ∀ a, Fin (n a) → Fin (n a) → ℚ}
    (hG : ComputableInPolyTime (fun a => RowTable.ofMatrix (Matrix.of (G a))) e RatTable.enc)
    (hs : ∀ a x y, G a x y = G a y x) :
    ComputableInPolyTime (fun a => RowTable.ofMatrix (Matrix.of (factor (G a)).2)) e RatTable.enc :=
  (Factor.compute_polyTime.comp hG).of_enc_eq fun a =>
    congrArg RatTable.enc (Factor.compute_eq (G a) (hs a)).symm

end SC.Solver

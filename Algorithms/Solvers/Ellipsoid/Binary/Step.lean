import Algorithms.Solvers.Ellipsoid.Theory.Run
import Algorithms.Solvers.Ellipsoid.Binary.Grid
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-! A binary implementation of an ellipsoid update. The factor update needs
one matrix-vector product and a rank-one correction after rounding the direction.
An acceptance flag freezes the result through the remaining clock ticks. -/
namespace MatrixAlgorithms.Ellipsoid.Binary

open Turing.MultiTapeTM Cslib Cslib.LinearAlgebra MatrixAlgorithms.Rational.Binary
open scoped RatTable Matrix

variable {d : ℕ}

/-- Flag, center and factor of the current ellipsoid. -/
abbrev Data := Bool × List ℚ × RatTable

abbrev encData := encProd encBool (encProd (encList encRat) RatTable.enc)

def pack (done : Bool) (e : State d) : Data :=
  (done, List.ofFn e.center, RowTable.ofMatrix e.factor)

def start (d : ℕ) (R : ℚ) : Data :=
  (false, List.replicate d 0, RowTable.tabulate d d fun i j => if i = j then R else 0)

def update (e : Data) (a : List ℚ) : Data :=
  let g := rounded (vecMul a e.2.2)
  let v := mulVec e.2.2 g
  let η := rate e.2.1.length
  (false, subScaled e.2.1 η v, rankOne e.2.2 (1 + 4*η^2) (-(η/2)) v g)

abbrev Query := List ℚ → Option (List ℚ)

/-- A single call to the supplied binary separation procedure on an active center. -/
def advance (q : Query) (e : Data) : Data :=
  if e.1 then e else (q e.2.1).elim (true, e.2) (update e)

def extract (e : Data) : Option (List ℚ) :=
  if e.1 then some e.2.1 else none

theorem start_eq (d : ℕ) (R : ℚ) : start d R = pack false (initial d R) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact List.ext_getElem (by simp [start, pack, initial]) (by simp [start, pack, initial])
  · apply tabulate_ofMatrix
    intro i j
    simp [initial, Matrix.one_apply, Fin.ext_iff]

theorem update_eq (e : State d) (a : Fin d → ℚ) :
    update (pack false e) (List.ofFn a) = pack false (e.step a) := by
  simp only [update, pack, vecMul_ofMatrix, rounded_ofFn, mulVec_ofMatrix,
    List.length_ofFn, subScaled_ofFn, rankOne_ofMatrix, State.step, shape]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.mul_vecMulVec, neg_smul, ← sub_eq_add_neg]

theorem advance_done (q : Query) (e : State d) :
    advance q (pack true e) = pack true e := rfl

theorem advance_active {q : Query} {oracle : Oracle d}
    (hq : ∀ z, q (List.ofFn z) = (oracle z).map List.ofFn) (e : State d) :
    advance q (pack false e) =
      match oracle e.center with
      | none => pack true e
      | some a => pack false (e.step a) := by
  change (q (List.ofFn e.center)).elim (pack true e) (update (pack false e)) = _
  rw [hq]
  cases oracle e.center
  · rfl
  · exact update_eq _ _

/-- The binary clock and output decoding implement the recursive rational program,
including timeout at zero and early acceptance. -/
theorem run_eq {q : Query} {oracle : Oracle d}
    (hq : ∀ z, q (List.ofFn z) = (oracle z).map List.ofFn) (N : ℕ) (e : State d) :
    extract ((advance q)^[N] (pack false e)) = (run oracle N e).map List.ofFn := by
  induction N generalizing e with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, advance_active hq, run]
    cases oracle e.center with
    | none =>
      change extract ((advance q)^[n] (pack true e)) = _
      rw [Function.iterate_fixed (advance_done q e)]
      rfl
    | some a => exact ih _

section Complexity

attribute [local irreducible] RatTable.enc encRat encUnary

variable {α : Type} {enc : α ↪ List Bool}

@[fun_prop] theorem start_polyTime {d : α → ℕ} {R : α → ℚ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hR : ComputableInPolyTime R enc encRat) :
    ComputableInPolyTime (fun x => start (d x) (R x)) enc encData := by
  polytime [start, RowTable.tabulate]

@[fun_prop] theorem update_polyTime {e : α → Data} {a : α → List ℚ}
    (he : ComputableInPolyTime e enc encData)
    (ha : ComputableInPolyTime a enc (encList encRat)) :
    ComputableInPolyTime (fun x => update (e x) (a x)) enc encData := by
  polytime [update]

theorem advance_polyTime {q : α → Query}
    (hq : ComputableInPolyTime (fun p : α × List ℚ => q p.1 p.2)
      (encProd enc (encList encRat)) (encSilentOption (encList encRat))) :
    ComputableInPolyTime (fun p : α × Data => advance (q p.1) p.2)
      (encProd enc encData) encData := by
  have h : ComputableInPolyTime (fun p : α × Data => q p.1 p.2.2.1)
      (encProd enc encData) (encSilentOption (encList encRat)) :=
    hq.comp (show ComputableInPolyTime (fun p : α × Data => (p.1,p.2.2.1))
      (encProd enc encData) (encProd enc (encList encRat)) by polytime)
  polytime [advance]

@[fun_prop] theorem extract_polyTime :
    ComputableInPolyTime extract encData (encSilentOption (encList encRat)) := by
  polytime [extract]

end Complexity

end MatrixAlgorithms.Ellipsoid.Binary

import Applications.Cut.Nonuniform.Solver.Binary.Round.Scales
import Applications.Cut.Nonuniform.Solver.Binary.Score
import Applications.Cut.Nonuniform.Supply.BitArrays
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt

/-! Distances, random projections and the exact length of each tape row.
All rational coordinates are computed from the supplied factor. -/
namespace SC.Solver.Round
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.SDP.Binary
open scoped RatTable

def squared (F : RatTable) : RatTable :=
  RowTable.tabulate F.numRows F.numRows fun i j =>
    sumQ F.numCols fun k =>
      (F.entry i k - F.entry j k) * (F.entry i k - F.entry j k)

def width (F : RatTable) := F.numCols + (scales (squared F)).length

def bit (l : List Bool) (start k : ℕ) := l.getD (k + start) false

def project (F : RatTable) (l : List Bool) (start : ℕ) : List ℚ :=
  (List.range F.numRows).map fun x =>
    sumQ F.numCols fun k => rationalSign (bit l start k) * F.entry x k

variable {n k m : ℕ} (G : Fin n → Fin n → ℚ) (l : List Bool)

theorem squared_eq (F : Fin n → Fin k → ℚ) :
    squared (RowTable.ofMatrix (Matrix.of F)) = Table.table (distances F) := by
  apply MatrixAlgorithms.Rational.Binary.tabulate_ofMatrix
  intro i j
  rw [RowTable.numCols_ofMatrix, sumQ_eq]
  simp [distances, sq]

theorem width_eq :
    width (RowTable.ofMatrix (Matrix.of (factor G).2)) = tapeLength G := by
  rw [width, squared_eq, Table.table, scales_eq, List.length_ofFn, RowTable.numCols_ofMatrix]
  rfl

theorem bit_eq (i : Fin m) (j : Fin k) :
    bit l (k*i.val) j.val = Tapes.rows m k l i j := by
  rw [bit, List.getD_eq_getElem?_getD, Tapes.rows]
  rfl

theorem project_eq (i : Fin m) :
    project (RowTable.ofMatrix (Matrix.of (factor G).2)) l (tapeLength G * i.val) =
      List.ofFn (fun x => rationalProj ((factor G).2 x)
        (TrialRAM.first G (Tapes.rows m (tapeLength G) l i))) := by
  rw [project, RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix, List.map_range_eq_ofFn]
  apply congrArg List.ofFn
  funext x
  rw [sumQ_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RowTable.entry_ofMatrix_of_lt _ x.isLt j.isLt, Matrix.of_apply]
  have h := bit_eq l i (Fin.castAdd (rationalScales (distances (factor G).2)).card j)
  exact congrArg (fun b => rationalSign b * (factor G).2 x j) h

section Complexity
attribute [local irreducible] RatTable.enc encRat encBits encNat

@[fun_prop] theorem squared_polyTime :
    ComputableInPolyTime squared RatTable.enc RatTable.enc := by
  polytime [squared, sumQ]

@[fun_prop] theorem width_polyTime : ComputableInPolyTime width RatTable.enc encUnary := by
  polytime [width]

@[fun_prop] theorem scaleWeight_polyTime : ComputableInPolyTime scaleWeight encRat encRat := by
  polytime [scaleWeight]

@[fun_prop] theorem sign_polyTime : ComputableInPolyTime rationalSign encBool encRat :=
  .of_finite _

variable {α : Type} {e : α ↪ List Bool} {F : α → RatTable} {w : α → List Bool}
  {start j : α → ℕ}

@[fun_prop] theorem bit_polyTime (hw : ComputableInPolyTime w e encBits)
    (hs : ComputableInPolyTime start e encUnary) (hj : ComputableInPolyTime j e encUnary) :
    ComputableInPolyTime (fun a => bit (w a) (start a) (j a)) e encBool := by
  polytime [bit]

@[fun_prop] theorem project_polyTime (hF : ComputableInPolyTime F e RatTable.enc)
    (hw : ComputableInPolyTime w e encBits) (hs : ComputableInPolyTime start e encUnary) :
    ComputableInPolyTime (fun a => project (F a) (w a) (start a)) e (encList encRat) := by
  polytime [project,sumQ]

end Complexity
end SC.Solver.Round

import CslibFrontier.Algorithms.LinearAlgebra.RowMatrix
import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat.Sum
import CslibFrontier.Tactic.PolyTime

/-!
Binary rational linear algebra for variable matrix sizes.

All the operations use Frontier's list and row table encodings. Dimensions use unary
headers, while reduced numerators and denominators use binary. The time and workspace
certificates apply to arbitrary tables, including malformed rows. The specifications
below identify the action on canonical encodings of matrices and vectors.
-/

namespace MatrixAlgorithms.Rational.Binary

open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped Matrix RatTable

variable {m n : ℕ}

/-- Exact rational dot product, discarding any unmatched suffix. -/
def dot (x y : List ℚ) := rowDot x y

/-- Multiply by the matrix with the table's declared shape. Missing entries read as zero. -/
def mulVec (A : RatTable) (v : List ℚ) : List ℚ :=
  rowsMulVec A.numRows A.numCols A.rows v

/-- Update a scaled table by a scaled outer product. -/
def rankOne (A : RatTable) (s t : ℚ) (v w : List ℚ) : RatTable :=
  RowTable.tabulate A.numRows A.numCols fun i j =>
    s * A.entry i j + t * (v.getD i 0 * w.getD j 0)

@[simp] theorem dot_ofFn (x y : Fin n → ℚ) :
    dot (List.ofFn x) (List.ofFn y) = x ⬝ᵥ y := by
  rw [dot, rowDot_eq_sum _ (n := n) (by simp)]
  simp [dotProduct, List.getD_eq_getElem?_getD]

@[simp] theorem mulVec_ofMatrix (A : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℚ) :
    mulVec (RowTable.ofMatrix A) (List.ofFn v) = List.ofFn (A *ᵥ v) := by
  apply List.ext_getElem (by simp [mulVec, rowsMulVec])
  intro i hi _
  simp [mulVec, rowsMulVec, RowTable.ofMatrix, List.getD_eq_getElem?_getD, Matrix.mulVec]
  rw [List.take_of_length_le (by simp)]
  exact dot_ofFn _ _

@[simp] theorem rankOne_ofMatrix (A : Matrix (Fin m) (Fin n) ℚ)
    (s t : ℚ) (v : Fin m → ℚ) (w : Fin n → ℚ) :
    rankOne (RowTable.ofMatrix A) s t (List.ofFn v) (List.ofFn w) =
      RowTable.ofMatrix (s • A + t • Matrix.vecMulVec v w) := by
  apply RowTable.eq_of_wellFormed_of_entry_eq (RowTable.wellFormed_tabulate _ _ _)
    (RowTable.wellFormed_ofMatrix _) rfl rfl
  intro i hi j hj
  change i < m at hi
  change j < n at hj
  simp [hi, hj, List.getD_eq_getElem?_getD, Matrix.vecMulVec]

section Complexity

attribute [local irreducible] RatTable.enc encRat

variable {α : Type} {enc : α ↪ List Bool}

/-- Tabulate the rational entries of a runtime-sized matrix. -/
@[fun_prop] theorem tabulate_polyTime {r c : α → ℕ} {g : α → ℕ → ℕ → ℚ}
    (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary)
    (hg : ComputableInPolyTime (fun p : TableIndex α => g p.ctx p.row p.col)
      (encTableIndex enc) encRat) :
    ComputableInPolyTime (fun a => RowTable.tabulate (r a) (c a) (g a))
      enc RatTable.enc := by
  unfold RowTable.tabulate
  refine RatTable.enc_mk_polyTime hr hc ?_
  exact ComputableInPolyTime.mapWithInput (by polytime)
    (ComputableInPolyTime.mapWithInput (by polytime)
      (hg.comp (encTableIndex_mk_polyTime enc (by polytime) (by polytime) (by polytime))))

private theorem dot_eq_sum (x y : List ℚ) :
    dot x y = ((List.range x.length).map fun i => x.getD i 0 * y.getD i 0).sum := by
  rw [dot, rowDot_eq_sum _ (le_refl x.length),
    Fin.sum_univ_eq_sum_range (fun i => x.getD i 0 * y.getD i 0), ← List.sum_toFinset]
  · simp [List.toFinset_range]
  · exact List.nodup_range

@[fun_prop] theorem dot_polyTime {x y : α → List ℚ}
    (hx : ComputableInPolyTime x enc (encList encRat))
    (hy : ComputableInPolyTime y enc (encList encRat)) :
    ComputableInPolyTime (fun a => dot (x a) (y a)) enc encRat := by
  simp only [dot_eq_sum]
  polytime

private theorem mulVec_eq_map (A : RatTable) (v : List ℚ) :
    mulVec A v = (List.range A.numRows).map fun i =>
      dot ((A.rows.getD i []).take A.numCols) v := by
  apply List.ext_getElem (by simp [mulVec, rowsMulVec])
  intro i hi _
  simp [mulVec, rowsMulVec, dot]

@[fun_prop] theorem mulVec_polyTime {A : α → RatTable} {v : α → List ℚ}
    (hA : ComputableInPolyTime A enc RatTable.enc)
    (hv : ComputableInPolyTime v enc (encList encRat)) :
    ComputableInPolyTime (fun a => mulVec (A a) (v a)) enc (encList encRat) := by
  simp only [mulVec_eq_map]
  polytime

@[fun_prop] theorem rankOne_polyTime {A : α → RatTable} {s t : α → ℚ} {v w : α → List ℚ}
    (hA : ComputableInPolyTime A enc RatTable.enc)
    (hs : ComputableInPolyTime s enc encRat) (ht : ComputableInPolyTime t enc encRat)
    (hv : ComputableInPolyTime v enc (encList encRat))
    (hw : ComputableInPolyTime w enc (encList encRat)) :
    ComputableInPolyTime (fun a => rankOne (A a) (s a) (t a) (v a) (w a))
      enc RatTable.enc := by
  polytime [rankOne, RowTable.tabulate]

end Complexity

end MatrixAlgorithms.Rational.Binary

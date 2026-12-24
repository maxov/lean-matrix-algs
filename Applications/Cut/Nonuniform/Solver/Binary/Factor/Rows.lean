import Applications.Cut.Nonuniform.Solver.Binary.Factor.Digits
import Algorithms.Matrix.Separation.Binary.Size

/-! Reuse the binary Schur sweep. Store one pivot row and its index
before each update. Symmetry makes that row the required pivot column.
The reversed stack order matches the coordinates of SC.factor. -/
namespace SC.Solver.Factor
open Cslib Cslib.LinearAlgebra MatrixAlgorithms.Rational MatrixAlgorithms.PSD
  MatrixAlgorithms.PSD.Binary Eliminate

abbrev Pivot := List ℚ × ℕ
abbrev State := RatTable × List Pivot

def step (s : State) (p : ℕ) : State :=
  (update s.1 p, (s.1.rows.getD p [],p) :: s.2)

def run (T : RatTable) := (List.range T.numRows).foldl step (initial T, [])

def piece (x : ℕ) (p : Pivot) :=
  let a := p.1.getD p.2 0
  if a = 0 then [] else (squares a⁻¹).map (fun v => p.1.getD x 0 * v)

def row (stack : List Pivot) (x : ℕ) := (stack.map (piece x)).flatten

def compute (T : RatTable) : RatTable :=
  let stack := (run T).2
  ⟨T.numRows,(row stack 0).length,(List.range T.numRows).map (row stack)⟩

variable {n : ℕ}

private def vector (x : Fin n) (v : Σ k : ℕ, Fin n → Fin k → ℚ) := List.ofFn (v.2 x)

private theorem row_eq (V L : List (Fin n)) (Q : Table n)
    (hs : ∀ i j, Q i j = Q j i) (past : List Pivot) (x : Fin n) :
    row (((L.map Fin.val).foldl step (tab Q,past)).2) x.val =
      vector x (eliminate V L (top Q)) ++ row past x.val := by
  induction L generalizing Q past with
  | nil => simp [row,eliminate,vector]
  | cons p L ih =>
    rw [List.map_cons,List.foldl_cons,step,update_eq]
    rw [ih _ (residual_symm hs _)]
    have pivot : ((tab Q).rows.getD p.val []).getD p.val 0 = top Q p p := tab_top Q p p
    have col : ((tab Q).rows.getD p.val []).getD x.val 0 = top Q x p :=
      (tab_top Q p x).trans (hs _ _)
    have head (a : Pivot) : row (a::past) x.val = piece x.val a ++ row past x.val := rfl
    rw [head,piece]
    by_cases h : top Q p p = 0
    · rw [residual_zero (show Q (.inl p) (.inl p) = 0 from h)]
      simp only [eliminate,h,ite_true,pivot,List.nil_append]
    simp only [eliminate,ite_eq_right h,column_map,pivot,col,squares_eq,List.map_ofFn,
      Function.comp_def]
    let z := eliminate V L (residual (top Q) p)
    let u := squareVector (top Q p p)⁻¹
    change List.ofFn (z.2 x) ++ (List.ofFn (fun i => top Q x p * u.2 i) ++ row past x.val) =
      List.ofFn (Fin.append (z.2 x) (fun i => top Q x p * u.2 i)) ++ row past x.val
    rw [List.ofFn_fin_append,List.append_assoc]

private theorem row_run (T : RatTable) (i : Fin T.numRows) :
    row (run T).2 i.val = vector i (factor (symmetric T)) := by
  have h : List.range T.numRows = (List.finRange T.numRows).map Fin.val := by
    exact List.ext_getElem (by simp) (by simp)
  rw [run,h,initial_eq,factor,Fin.sort_univ,factorList]
  rw [row_eq (List.finRange T.numRows) _ _ (augment_symm (symmetric_transpose T))]
  rw [show row [] i.val = [] by rfl,List.append_nil]
  rfl

theorem compute_eq (G : Fin n → Fin n → ℚ) (hs : ∀ x y, G x y = G y x) :
    compute (RowTable.ofMatrix (Matrix.of G)) =
      RowTable.ofMatrix (Matrix.of (factor G).2) := by
  by_cases empty : n = 0
  · subst n
    simp [compute,run,RowTable.ofMatrix,initial,row,factor,factorList,eliminate]
  let T := RowTable.ofMatrix (Matrix.of G)
  have eq (i : Fin n) : row (run T).2 i.val = List.ofFn ((factor G).2 i) := by
    have tr : (Matrix.of G).transpose = Matrix.of G := by ext x y; exact hs _ _
    have h := row_run T i
    rw [show symmetric T = Matrix.of G from symmetric_ofMatrix _ tr] at h
    exact h
  have w : (row (run T).2 0).length = (factor G).1 :=
    (congrArg List.length (eq ⟨0,Nat.pos_of_ne_zero empty⟩)).trans List.length_ofFn
  apply RowTable.ext
  · rfl
  · exact w
  change (List.range n).map (row (run T).2) = List.ofFn fun i => List.ofFn ((factor G).2 i)
  rw [List.map_range_eq_ofFn]
  exact congrArg List.ofFn (funext eq)

end SC.Solver.Factor

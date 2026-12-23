import Algorithms.Matrix.Elimination.Theory.GaussJordan
import Algorithms.Matrix.Rational.Theory.Schur
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.FinRange

/-!
# Exact separation of a rational symmetric matrix

Eliminate the first n indices of [A I; I 0]. At every step the top
block is the Gram matrix, with respect to A, of the columns in the
lower left block. Thus a negative diagonal or an indefinite pair in
the top block gives an original-space witness immediately.
-/
namespace MatrixAlgorithms.PSD
open MatrixAlgorithms.Rational
variable {n : ℕ}

abbrev Index (n : ℕ) := Fin n ⊕ Fin n
abbrev Table (n : ℕ) := Index n → Index n → ℚ

def augment (A : Matrix (Fin n) (Fin n) ℚ) : Table n
  | .inl i, .inl j => A i j
  | .inr i, .inl j | .inl i, .inr j => if i = j then 1 else 0
  | .inr _, .inr _ => 0

/-- Store every entry once before starting the next elimination. -/
@[noinline] def freeze (Q : Table n) : Table n :=
  let e : Index n ≃ Fin (n+n) := finSumFinEquiv
  let data := Elimination.storeMatrix (Matrix.of fun i j => Q (e.symm i) (e.symm j))
  fun i j => Elimination.readMatrix data (e i) (e j)

theorem freeze_eq (Q : Table n) : freeze Q = Q := by
  funext i j
  simp [freeze,Elimination.read_store]

def top (Q : Table n) (i j : Fin n) := Q (.inl i) (.inl j)
def direction (Q : Table n) (i r : Fin n) := Q (.inr r) (.inl i)

/-- A negative pivot reports itself. For a zero pivot, look for a nonzero
entry in its column. Only a wholly zero column can safely be skipped. -/
def detect (Q : Table n) (i : Fin n) : Option (Fin n) :=
  if top Q i i < 0 then some i
  else if top Q i i = 0 then (List.finRange n).find? fun j => top Q j i != 0
  else none

/-- The second case clears the off-diagonal denominator. Its quadratic
form is exactly minus the square of twice the offending entry. -/
def witness (Q : Table n) (i j : Fin n) : Fin n → ℚ :=
  if i = j then direction Q i
  else fun r => (2 * top Q j i) * direction Q j r - (top Q j j + 1) * direction Q i r

def sweep : List (Fin n) → Table n → Option (Fin n → ℚ)
  | [], _ => none
  | i :: rows, Q =>
    match detect Q i with
    | some j => some (witness Q i j)
    | none => sweep rows (freeze (residual Q (.inl i)))

def separate (A : Matrix (Fin n) (Fin n) ℚ) : Option (Fin n → ℚ) :=
  sweep (List.finRange n) (augment A)

end MatrixAlgorithms.PSD

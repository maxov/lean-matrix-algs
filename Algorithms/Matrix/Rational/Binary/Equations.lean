import Algorithms.Matrix.Rational.Theory.Equations
import Algorithms.Matrix.Rational.Binary

/-! Uniform bit complexity of affine parametrization. Projecting a vector
is a list of coordinate reads. Lifting also pays for computing the
normalized offset and every column of the kernel basis. -/
namespace MatrixAlgorithms.Rational.Equations
namespace Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM MatrixAlgorithms.Rational.Binary
open scoped Matrix RatTable RationalElimResult LinearSystemInput LinearSolveResult

def k (T : RatTable) := (ratKernelBasis T).length

def N (T : RatTable) : RatTable :=
  RowTable.tabulate T.numCols (k T) fun i j =>
    ((ratKernelBasis T).getD j []).getD i 0

def project (T : RatTable) (x : List ℚ) : List ℚ :=
  (rationalElim T).nonPivotCols.map fun i => x.getD i 0

def solution (T : RatTable) (b : List ℚ) := (ratSolve ⟨T,b⟩).solution

def candidate (T : RatTable) (b : List ℚ) : List ℚ :=
  (List.range T.numCols).map fun i => ((solution T b).getD []).getD i 0

def offset (T : RatTable) (b : List ℚ) : List ℚ :=
  let p := candidate T b
  subScaled p 1 (mulVec (N T) (project T p))

def lift (T : RatTable) (b y : List ℚ) : List ℚ :=
  subScaled (offset T b) (-1) (mulVec (N T) y)

section Correctness

variable {m d : ℕ} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)

theorem N_eq : N (RowTable.ofMatrix A) = RowTable.ofMatrix (Equations.N A) := by
  apply tabulate_ofMatrix
  intro i j
  rw [List.getD_eq_getElem _ _ j.isLt]
  rfl

theorem project_eq (x : Fin d → ℚ) :
    project (RowTable.ofMatrix A) (List.ofFn x) = List.ofFn (Equations.project A x) := by
  unfold project
  apply List.ext_getElem
  · rw [List.length_map,List.length_ofFn]
    exact free_length A
  intro i hi hj
  rw [List.getElem_map,List.getElem_ofFn]
  rw [List.length_ofFn] at hj
  change (List.ofFn x).getD (column A ⟨i,hj⟩).val 0 = x (column A ⟨i,hj⟩)
  simp [List.getD_eq_getElem?_getD]

theorem candidate_eq :
    candidate (RowTable.ofMatrix A) (List.ofFn b) = List.ofFn (Equations.candidate A b) := by
  rw [candidate,RowTable.numCols_ofMatrix,List.map_range_eq_ofFn]
  rfl

theorem offset_eq :
    offset (RowTable.ofMatrix A) (List.ofFn b) = List.ofFn (Equations.offset A b) := by
  simp [offset,N_eq,candidate_eq,project_eq,Equations.offset]

theorem lift_eq (y : Fin (Equations.k A) → ℚ) :
    lift (RowTable.ofMatrix A) (List.ofFn b) (List.ofFn y) = List.ofFn (Equations.lift A b y) := by
  simp [lift,offset_eq,N_eq,Equations.lift]

end Correctness

section Complexity
attribute [local irreducible] RatTable.enc encRat RationalElimResult.enc LinearSystemInput.enc
  LinearSolveResult.enc
variable {α : Type} {e : α ↪ List Bool} {T : α → RatTable} {b y : α → List ℚ}

@[fun_prop] theorem k_polyTime (hT : ComputableInPolyTime T e RatTable.enc) :
    ComputableInPolyTime (fun a => k (T a)) e encUnary := by
  polytime [k]

@[fun_prop] theorem N_polyTime (hT : ComputableInPolyTime T e RatTable.enc) :
    ComputableInPolyTime (fun a => N (T a)) e RatTable.enc := by
  polytime [N]

@[fun_prop] theorem project_polyTime (hT : ComputableInPolyTime T e RatTable.enc)
    (hb : ComputableInPolyTime b e (encList encRat)) :
    ComputableInPolyTime (fun a => project (T a) (b a)) e (encList encRat) := by
  polytime [project]

@[fun_prop] theorem solution_polyTime (hT : ComputableInPolyTime T e RatTable.enc)
    (hb : ComputableInPolyTime b e (encList encRat)) :
    ComputableInPolyTime (fun a => solution (T a) (b a)) e (encSilentOption (encList encRat)) := by
  polytime [solution]

@[fun_prop] theorem candidate_polyTime (hT : ComputableInPolyTime T e RatTable.enc)
    (hb : ComputableInPolyTime b e (encList encRat)) :
    ComputableInPolyTime (fun a => candidate (T a) (b a)) e (encList encRat) := by
  polytime [candidate]

@[fun_prop] theorem offset_polyTime (hT : ComputableInPolyTime T e RatTable.enc)
    (hb : ComputableInPolyTime b e (encList encRat)) :
    ComputableInPolyTime (fun a => offset (T a) (b a)) e (encList encRat) := by
  polytime [offset]

@[fun_prop] theorem lift_polyTime (hT : ComputableInPolyTime T e RatTable.enc)
    (hb : ComputableInPolyTime b e (encList encRat))
    (hy : ComputableInPolyTime y e (encList encRat)) :
    ComputableInPolyTime (fun a => lift (T a) (b a) (y a)) e (encList encRat) := by
  polytime [lift]

end Complexity
end Binary


section Family
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
variable {α : Type} {e : α ↪ List Bool} {m d : α → ℕ}
    {A : ∀ a, Matrix (Fin (m a)) (Fin (d a)) ℚ} {b : ∀ a, Fin (m a) → ℚ}

theorem consistent_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat)) :
    ComputableInPolyTime (fun a => consistent (A a) (b a)) e encBool := by
  change ComputableInPolyTime
    (fun a => (Binary.solution (RowTable.ofMatrix (A a)) (List.ofFn (b a))).isSome) e encBool
  polytime

theorem k_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc) :
    ComputableInPolyTime (fun a => k (A a)) e encUnary :=
  Binary.k_polyTime hA

theorem N_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc) :
    ComputableInPolyTime (fun a => RowTable.ofMatrix (N (A a))) e RatTable.enc :=
  (Binary.N_polyTime hA).of_enc_eq fun a => congrArg _ (Binary.N_eq (A a)).symm

theorem offset_polyTime
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat)) :
    ComputableInPolyTime (fun a => List.ofFn (offset (A a) (b a))) e (encList encRat) :=
  (Binary.offset_polyTime hA hb).of_enc_eq fun a => congrArg _ (Binary.offset_eq (A a) (b a)).symm

theorem lift_polyTime {y : ∀ a, Fin (k (A a)) → ℚ}
    (hA : ComputableInPolyTime (fun a => RowTable.ofMatrix (A a)) e RatTable.enc)
    (hb : ComputableInPolyTime (fun a => List.ofFn (b a)) e (encList encRat))
    (hy : ComputableInPolyTime (fun a => List.ofFn (y a)) e (encList encRat)) :
    ComputableInPolyTime (fun a => List.ofFn (lift (A a) (b a) (y a))) e (encList encRat) :=
  (Binary.lift_polyTime hA hb hy).of_enc_eq fun a =>
    congrArg _ (Binary.lift_eq (A a) (b a) (y a)).symm

end Family

end MatrixAlgorithms.Rational.Equations

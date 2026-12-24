import Applications.SDP.Theory.MaxCut
import Applications.SDP.Theory.Theta
import Algorithms.Solvers.SDP.Binary.Pattern

/-! Encode both graph programs by tabulating scalar coefficients.
The input table stores ordered weights for MaxCut and an adjacency
matrix for theta. Each input has one row and column per vertex. -/
namespace MatrixAlgorithms.SDP.GraphBinary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM Binary MatrixAlgorithms.Rational.Binary
open scoped RatTable
variable {n : ℕ}

def free (cut : Bool) (A : RatTable) (i j : ℕ) :=
  if cut then decide (i ≠ j) else decide (i = j ∨ (A.entry i j = 0 ∧ A.entry j i = 0))

def coeff (cut : Bool) (A : RatTable) (k i j : ℕ) : ℚ :=
  Mask.coeff A.numRows (if cut then 1 else 0) (free cut A i j) k i j

def core (cut : Bool) (A : RatTable) : List Data :=
  tab (A.numRows*A.numRows) A.numRows (coeff cut A) :: Mask.box A.numRows (Pattern.cap A.numRows)

def thetaBlocks (A : RatTable) : List Data :=
  scalar (A.numRows*A.numRows) (fun k =>
    (if k = 0 then 1 else 0) - sumQ A.numRows (fun i => coeff false A k i i)) :: core false A

def score (cut : Bool) (A : RatTable) : List ℚ :=
  (List.range (A.numRows*A.numRows)).map fun k =>
    sumQ A.numRows fun i => sumQ A.numRows fun j =>
      if cut then A.entry i j / 2 * (0 - coeff cut A (k+1) i j)
      else coeff cut A (k+1) i j

def matrix (cut : Bool) (A : RatTable) (x : List ℚ) : RatTable :=
  RowTable.tabulate A.numRows A.numRows fun i j =>
    Mask.read A.numRows (if cut then 1 else 0) (free cut A i j) x i j

def fill (M : RatTable) : RatTable :=
  let r := (1 - sumQ M.numRows fun i => M.entry i i) / M.numRows
  RowTable.tabulate M.numRows M.numRows fun i j =>
    M.entry i j + r*(if i = j then 1 else 0)

def model (cut : Bool) (A : Block n ℚ) : Pattern n :=
  if cut then MaxCut.pattern n else Theta.pattern A

variable (cut : Bool) (A : Block n ℚ)

theorem free_eq (i j : Fin n) :
    free cut (RowTable.ofMatrix A) i.val j.val = (model cut A).free i j := by
  cases cut <;> simp [free,model,MaxCut.pattern,Theta.pattern,Fin.val_inj]

theorem coeff_eq (k : Fin (n*n+1)) (i j : Fin n) :
    coeff cut (RowTable.ofMatrix A) k.val i.val j.val =
      slot ((model cut A).entry i j) k := by
  rw [coeff,free_eq,RowTable.numRows_ofMatrix]
  have hd : (if cut then 1 else 0 : ℚ) = (model cut A).diag := by cases cut <;> rfl
  rw [hd,Mask.coeff_eq]

theorem core_eq : core cut (RowTable.ofMatrix A) = blocks (model cut A).core := by
  simp only [core,RowTable.numRows_ofMatrix,Mask.box_eq,Pattern.core,blocks,List.map_cons]
  rw [tab_eq _ _ (Pattern.symmetric _) (coeff_eq cut A)]
  cases cut <;> rfl

theorem thetaBlocks_eq : thetaBlocks (RowTable.ofMatrix A) = blocks (Theta.system A) := by
  rw [thetaBlocks,core_eq,RowTable.numRows_ofMatrix]
  simp only [blocks,Theta.system,List.map_cons]
  congr 1
  apply scalar_eq
  intro k
  simp only [slot_sub,slot_const,slot_sum,sumQ_eq,coeff_eq,model,Bool.false_eq_true,ite_false]

theorem score_cut_eq : score true (RowTable.ofMatrix A) = List.ofFn (MaxCut.objective A).2 := by
  rw [score,RowTable.numRows_ofMatrix,List.map_range_eq_ofFn]
  apply congrArg List.ofFn
  ext k
  change _ = slot (MaxCut.objective A) k.succ
  simp only [MaxCut.objective,slot_sum,slot_sub,slot_const,slot_smul,sumQ_eq,ite_true,
    Fin.val_succ,Nat.succ_ne_zero,ite_false]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RowTable.entry_ofMatrix_of_lt _ i.isLt j.isLt,←Fin.val_succ,coeff_eq]
  rfl

theorem score_theta_eq : score false (RowTable.ofMatrix A) = List.ofFn (Theta.objective A).2 := by
  rw [score,RowTable.numRows_ofMatrix,List.map_range_eq_ofFn]
  apply congrArg List.ofFn
  ext k
  change _ = slot (Theta.objective A) k.succ
  simp only [Theta.objective,Pattern.score,slot_sum,slot_smul,sumQ_eq,Bool.false_eq_true,
    ite_false,Matrix.of_apply,one_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact coeff_eq false A k.succ i j

theorem matrix_eq (v : Pattern.Array n ℚ) :
    matrix cut (RowTable.ofMatrix A) (List.ofFn v) = RowTable.ofMatrix ((model cut A).read v) := by
  rw [matrix,RowTable.numRows_ofMatrix]
  apply tabulate_ofMatrix
  intro i j
  rw [free_eq]
  have hd : (if cut then 1 else 0 : ℚ) = (model cut A).diag := by cases cut <;> rfl
  rw [hd,Mask.read_eq]

theorem fill_eq :
    fill (RowTable.ofMatrix A) = RowTable.ofMatrix (Theta.fill A) := by
  unfold fill
  rw [RowTable.numRows_ofMatrix,sumQ_eq]
  apply tabulate_ofMatrix
  intro i j
  simp [Theta.fill,Matrix.trace,Matrix.one_apply,Fin.val_inj]

end MatrixAlgorithms.SDP.GraphBinary

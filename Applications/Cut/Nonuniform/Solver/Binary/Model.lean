import Applications.Cut.Nonuniform.Solver.Theory.Solve
import Algorithms.Solvers.SDP.Binary.Pattern

/-! Coefficient tables of the Gram SDP and exact output normalization. -/
namespace SC.Solver.Table
open Cslib Cslib.LinearAlgebra MatrixAlgorithms.SDP MatrixAlgorithms.SDP.Binary
  MatrixAlgorithms.Rational.Binary
open scoped RatTable

def entry (n k i j : ℕ) := Mask.coeff n 0 true k i j

def dist (n k i j : ℕ) := entry n k i i + entry n k j j - 2 * entry n k i j

def total (W : RatTable) (k : ℕ) :=
  sumQ W.numRows fun i => sumQ W.numRows fun j =>
    W.entry i j * dist W.numRows k i j

def tri (n i j k : ℕ) :=
  if i ≠ j ∧ j ≠ k ∧ i ≠ k then
    [scalar (n*n) fun p => dist n p i j + dist n p j k - dist n p i k]
  else []

def triples (n : ℕ) :=
  ((List.range n).map fun i => ((List.range n).map fun j =>
    ((List.range n).map fun k => tri n i j k).flatten).flatten).flatten

def model (D : RatTable) (B : ℚ) : List Data :=
  let n := D.numRows
  scalar (n*n) (fun k => total D k - if k = 0 then 1 else 0) ::
    ((tab (n*n) n (entry n) :: Mask.box n B) ++ triples n)

def linear (C : RatTable) :=
  (List.range (C.numRows*C.numRows)).map fun k => -total C (k+1)

def matrix (n : ℕ) (v : List ℚ) :=
  RowTable.tabulate n n (Mask.read n 0 true v)

def mass (D Q : RatTable) :=
  sumQ D.numRows fun i => sumQ D.numRows fun j =>
    D.entry i j * (Q.entry i i + Q.entry j j - 2 * Q.entry i j)

def normalize (D Q : RatTable) :=
  let w := mass D Q
  RowTable.tabulate D.numRows D.numRows fun i j => Q.entry i j / w

def table {n : ℕ} (A : Fin n → Fin n → ℚ) : RatTable := RowTable.ofMatrix (Matrix.of A)

variable {n : ℕ} (D : Fin n → Fin n → ℚ) (B : ℚ)

theorem entry_eq (k : Fin (n*n+1)) (i j : Fin n) :
    entry n k.val i.val j.val = slot ((gram n B).entry i j) k :=
  Mask.coeff_eq (gram n B) k i j

theorem dist_eq (k : Fin (n*n+1)) (i j : Fin n) :
    dist n k.val i.val j.val = slot (distance B i j) k := by
  simp only [dist,distance,slot_sub,slot_add,slot_smul,entry_eq B]

theorem total_eq (k : Fin (n*n+1)) : total (table D) k.val = slot (score D B) k := by
  simp only [total,table,score,RowTable.numRows_ofMatrix,slot_sum,slot_smul,sumQ_eq,dist_eq B]
  simp

theorem tri_eq (i j k : Fin n) : tri n i.val j.val k.val = blocks (triangle B i j k) := by
  simp only [tri,triangle,ne_eq,Fin.val_inj]
  split
  · simp only [blocks,List.map_cons,List.map_nil,List.cons.injEq,and_true]
    apply scalar_eq
    intro p
    simp only [slot_add,slot_sub,dist_eq B]
  · rfl

theorem triples_eq (m : ℕ) : triples m = blocks (triangles m B) := by
  simp only [triples,blocks,triangles,List.map_flatten,List.map_ofFn,Function.comp_def,
    List.map_range_eq_ofFn,tri_eq B]

theorem model_eq : model (table D) B = blocks (system D B) := by
  have rows : (table D).numRows = n := rfl
  simp only [model,rows,triples_eq B,Mask.box_eq,system,blocks,Pattern.core,List.map_cons,
    List.map_append]
  rw [tab_eq _ _ (gram n B).symmetric (entry_eq B)]
  congr 1
  apply scalar_eq
  intro k
  simp only [slot_sub,slot_const,total_eq D B]

theorem linear_eq : linear (table D) = List.ofFn (objective D B).2 := by
  have rows : (table D).numRows = n := rfl
  rw [linear,rows,List.map_range_eq_ofFn]
  apply congrArg List.ofFn
  funext k
  change -total (table D) k.succ.val = slot (objective D B) k.succ
  rw [objective,slot_smul,total_eq D B,neg_one_mul]

theorem matrix_eq (v : Pattern.Array n ℚ) :
    matrix n (List.ofFn v) = table ((gram n B).read v) :=
  tabulate_ofMatrix _ _ (Mask.read_eq (gram n B) v)

theorem mass_eq (Q : Fin n → Fin n → ℚ) : mass (table D) (table Q) = gramCost D Q := by
  simp [mass,table,gramCost,sumQ_eq]

theorem normalize_eq (Q : Fin n → Fin n → ℚ) :
    normalize (table D) (table Q) = table (normalizeGram D Q) := by
  have rows : (table D).numRows = n := rfl
  simp only [normalize,rows,mass_eq]
  apply tabulate_ofMatrix
  intro i j
  simp [table,normalizeGram]

end SC.Solver.Table

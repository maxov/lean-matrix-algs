import Algorithms.Matrix.Separation.Binary.Table

/-! Binary algorithm for separating a symmetric matrix. The state stores
one augmented table and the first unprocessed row. Upon detection the
state stays fixed, so that the final pass can read out the direction. -/
namespace MatrixAlgorithms.PSD
namespace Binary
open Cslib Cslib.LinearAlgebra Matrix MatrixAlgorithms.Rational
variable {n : ℕ}

abbrev Cursor := RatTable × ℕ

def violation (n : ℕ) (T : RatTable) (k : ℕ) : Option ℕ :=
  if T.entry k k < 0 then some k
  else if T.entry k k = 0 then (List.range n).find? fun j => T.entry j k != 0
  else none

def output (n : ℕ) (T : RatTable) (k j : ℕ) : List ℚ :=
  (List.range n).map fun i =>
    if k = j then T.entry (n+i) k
    else (2 * T.entry j k) * T.entry (n+i) j - (T.entry j j + 1) * T.entry (n+i) k

def advance (n : ℕ) (s : Cursor) (_ : ℕ) : Cursor :=
  if (violation n s.1 s.2).isSome then s else (update s.1 s.2, s.2+1)

def finish (n : ℕ) (s : Cursor) : Option (List ℚ) :=
  if s.2 < n then (violation n s.1 s.2).map (output n s.1 s.2) else none

def run (T : RatTable) : Cursor :=
  (List.range T.numRows).foldl (advance T.numRows) (initial T,0)

def search (T : RatTable) : Option (List ℚ) := finish T.numRows (run T)

private theorem range_eq (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

theorem violation_eq (Q : Table n) (i : Fin n) :
    violation n (tab Q) i.val = (detect Q i).map Fin.val := by
  simp only [violation,detect,tab_top,range_eq,List.find?_map,Function.comp_def]
  split_ifs <;> rfl

theorem output_eq (Q : Table n) (i j : Fin n) :
    output n (tab Q) i.val j.val = List.ofFn (witness Q i j) := by
  rw [output, range_eq,List.map_map,List.ofFn_eq_map]
  apply congrArg (List.map · (List.finRange n))
  funext r
  by_cases h : i = j <;> simp [witness,h,Fin.val_inj]

private theorem stalled (Q : Table n) (i j : Fin n) (h : detect Q i = some j)
    (steps : List ℕ) :
    steps.foldl (advance n) (tab Q,i.val) = (tab Q,i.val) := by
  induction steps with
  | nil => rfl
  | cons x xs ih =>
    have keep : advance n (tab Q,i.val) x = (tab Q,i.val) := by
      simp [advance,violation_eq,h]
    rw [List.foldl_cons,keep,ih]

private theorem run_eq (Q : Table n) (steps : List ℕ) {i : ℕ} (len : i+steps.length = n) :
    finish n (steps.foldl (advance n) (tab Q,i)) =
    (sweep ((List.finRange n).drop i) Q).map List.ofFn := by
  induction steps generalizing i Q with
  | nil =>
    have eq : i = n := by simpa using len
    subst i
    rw [List.drop_eq_nil_of_le (by simp)]
    simp [finish,sweep]
  | cons x xs ih =>
    rw [List.length_cons] at len
    have lt : i < n := by omega
    let p : Fin n := ⟨i,lt⟩
    have next : (List.finRange n).drop i = p :: (List.finRange n).drop (i+1) := by
      rw [List.drop_eq_getElem_cons (by simpa using lt)]
      simp [p]
    rw [next,sweep,List.foldl_cons]
    change finish n (xs.foldl _ (advance n (tab Q,p.val) x)) = _
    cases h : detect Q p with
    | some j =>
      have keep : advance n (tab Q,p.val) x = (tab Q,p.val) := by simp [advance,violation_eq,h]
      rw [keep,stalled Q p j h]
      simp [finish,p.isLt,violation_eq,h,output_eq]
    | none =>
      have go : advance n (tab Q,p.val) x = (tab (residual Q (.inl p)), i+1) := by
        simp only [advance,violation_eq,h,Option.map_none,Option.isSome_none,
          Bool.false_eq_true,ite_false,update_eq]
        rfl
      rw [go,ih _ (by omega),freeze_eq]

theorem search_eq (T : RatTable) : search T = (separate (symmetric T)).map List.ofFn := by
  rw [search,run,initial_eq,run_eq _ _ (by simp),List.drop_zero]
  rfl

theorem search_ofMatrix (A : Matrix (Fin n) (Fin n) ℚ) (sym : Aᵀ = A) :
    search (RowTable.ofMatrix A) = (separate A).map List.ofFn := by
  rw [search_eq,symmetric_ofMatrix A sym]

end Binary

end MatrixAlgorithms.PSD

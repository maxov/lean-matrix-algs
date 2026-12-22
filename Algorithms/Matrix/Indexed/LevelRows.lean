import Algorithms.Matrix.Indexed.Kernel

/-! A partition label is local to one level. Pack the arrays into disjoint
ranges of global row indices, with a trailing cell after every level. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Levels
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {n : ℕ}

def words (x : Fin n → Fin n) : Cells := List.ofFn fun i => .inl (x i).val

def shift (b : ℕ) (x : Fin n → Fin n) : Cells :=
  List.ofFn (fun i => .inl ((x i).val + b)) ++ [.inl 0]

def blank (n k : ℕ) : Cells := List.replicate n (.inl (k*n+1)) ++ [.inl 0]

def rows (b : ℕ) : List (Fin n → Fin n) → Cells
  | [] => []
  | x :: xs => shift b x ++ rows (b+n) xs

theorem rows_ofFn {m : ℕ} (f : Fin m → Fin n → Fin n) (b : ℕ) :
    rows b (List.ofFn f) =
      (List.ofFn fun i => shift (n*i.val+b) (f i)).flatten := by
  induction m generalizing b with
  | zero => simp [rows]
  | succ m ih =>
    rw [List.ofFn_succ,rows,ih,List.ofFn_succ,List.flatten_cons]
    simp only [Fin.val_zero,mul_zero,zero_add,Fin.val_succ,Nat.mul_succ,Nat.add_assoc]
    rw [Nat.add_comm b n]

theorem length (xs : List (Fin n → Fin n)) (b : ℕ) :
    (rows b xs).length = xs.length*(n+1) := by
  induction xs generalizing b with
  | nil => simp [rows]
  | cons x xs ih => rw [rows,List.length_append,ih,List.length_cons,Nat.succ_mul]; simp [shift,add_comm]

end MatrixAlgorithms.Indexed.Levels

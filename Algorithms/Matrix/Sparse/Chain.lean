import Algorithms.Matrix.Sparse.ChainStep
import Algorithms.Machine.Record.VariableFold

/-! Apply a stream of square COO operators with variable numbers of
entries. The matrix data follows the vector, with one temporary
vector above the stream. The count includes all pointer updates. -/
noncomputable section
namespace MatrixAlgorithms.COO.Chain
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {s t : D} {p q r n z w : ℕ} {x : Vec n} {A : COO n n z}
variable {α : Type} {count : α → ℕ} (matrix : ∀ a, COO n n (count a)) (xs : List α)

def record (a : α) := triplesEnc.encode (matrix a).triples
def cells := xs.flatMap (record matrix)
def work (n : ℕ) (count : α → ℕ) (xs : List α) :=
  (xs.map (fun a => 11*n+16*count a+21+2)).sum+2

def run : Block := .loop (belowLength 15 16) step

theorem run_spec (h : Header n p q r s) (mat : OutputsSlice s.mem p (cells matrix xs))
    (vec : Holds s q x) (lo : q+n ≤ p) (hi : p+(cells matrix xs).length = r)
    (room : r+n < 2^w) :
    ∃ t, Exec w run s t (work n count xs) ∧ Header n r q r t ∧
      Holds t q (xs.foldl (fun v a => (matrix a).matrix.mulVec v) x) ∧
      ∀ j, (j < q ∨ q+n ≤ j) → (j < r ∨ r+n ≤ j) → t.mem j = s.mem j := by
  let I (i : ℕ) (v : Vec n) (u : D) :=
    Header n i q r u ∧ Holds u q v ∧ q+n ≤ i ∧
      ∀ j, (j < q ∨ q+n ≤ j) → (j < r ∨ r+n ≤ j) → u.mem j = s.mem j
  obtain ⟨t,go,out,res,_,fr⟩ := Record.fold_spec (ptr := 15) (stop := 16)
    (enc := record matrix) (body := step) (xs := xs) (p := p) (q := r) (init := x)
    (fun v a => (matrix a).matrix.mulVec v) (fun a => 11*n+16*count a+21) I
    (fun a => by rw [record,triples_length]; unfold height weights columns; omega)
    (fun _ _ _ inv => ⟨inv.1.cur,inv.1.scratch⟩) (by
      rintro a i v u ⟨head,data,sep,keep⟩ row endAt
      rw [record,triples_length] at endAt ⊢
      obtain ⟨z,exec,next,product,safe⟩ := step_spec head row data sep endAt room
      exact ⟨z,exec,⟨next,product,by omega,
        fun j hj gj => (safe _ hj gj).trans (keep _ hj gj)⟩,fun j hj gj => safe _ (by omega) (.inl gj)⟩)
    (by omega : r < 2^w) hi ⟨h,vec,lo,fun _ _ _ => rfl⟩ mat
  exact ⟨t,go,out,res,fr⟩

theorem cells_length_le {limit : ℕ} (cap : ∀ a, count a ≤ limit) :
    (cells matrix xs).length ≤ xs.length*(3*limit+3) := by
  induction xs with
  | nil => simp [cells]
  | cons a xs ih =>
    unfold cells at ih ⊢
    rw [List.flatMap_cons,List.length_append,record,triples_length,List.length_cons,Nat.succ_mul]
    unfold height weights columns
    have := cap a
    omega

theorem work_le {limit : ℕ} (count : α → ℕ) (n : ℕ) (cap : ∀ a, count a ≤ limit) :
    work n count xs ≤ xs.length*(11*n+16*limit+23)+2 := by
  induction xs with
  | nil => simp [work]
  | cons a xs ih =>
    simp only [work,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢
    have := cap a
    omega

end MatrixAlgorithms.COO.Chain

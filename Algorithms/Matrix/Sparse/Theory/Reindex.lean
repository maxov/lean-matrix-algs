import Algorithms.Matrix.Sparse.MulVec.Theory

/-! Changing the numbering of a sparse operator preserves its entry
order, including repeated coordinates and explicit zeros. -/
noncomputable section
namespace MatrixAlgorithms.COO
variable {m n u v z : ℕ} (A : COO m n z) (e : Fin u ≃ Fin m) (f : Fin v ≃ Fin n)

def reindex : COO u v z := ⟨e.symm ∘ A.row,f.symm ∘ A.col,A.value⟩

theorem reindex_mul (x : Vec n) :
    (A.reindex e f).matrix.mulVec (x ∘ f) = (A.matrix.mulVec x) ∘ e := by
  funext i
  rw [Function.comp_apply,mul_apply,mul_apply]
  simp [reindex,Equiv.eq_symm_apply]

theorem reindex_fold {α : Type} {count : α → ℕ} (op : ∀ a, COO n n (count a))
    (xs : List α) (x : Vec n) :
    xs.foldl (fun y a => ((op a).reindex f f).matrix.mulVec y) (x ∘ f) =
      (xs.foldl (fun y a => (op a).matrix.mulVec y) x) ∘ f := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,List.foldl_cons,reindex_mul,ih]

end MatrixAlgorithms.COO

import Algorithms.Matrix.Sparse.Theory.Support
import Mathlib.Algebra.BigOperators.Fin

/-! Encode a stream of triples on selected rows and columns. Repeated
coordinates contribute additively. Zero entries do not require special
handling. -/
noncomputable section
namespace MatrixAlgorithms.COO
open Finset Matrix
variable {V W : Type} [DecidableEq V] [DecidableEq W]
  (A : Finset V) (B : Finset W) (xs : List (V × W × ℝ))

def restrictStream :=
  xs.filter (fun e => decide (e.1 ∈ A ∧ e.2.1 ∈ B))

def ofStream : COO A.card B.card (restrictStream A B xs).length where
  row i := A.equivFin ⟨((restrictStream A B xs).get i).1,
    (of_decide_eq_true (List.mem_filter.mp (List.get_mem _ i)).2).1⟩
  col i := B.equivFin ⟨((restrictStream A B xs).get i).2.1,
    (of_decide_eq_true (List.mem_filter.mp (List.get_mem _ i)).2).2⟩
  value i := ((restrictStream A B xs).get i).2.2

def total (xs : List (V × W × ℝ)) (u : V) (v : W) :=
  (xs.map (fun e => if u = e.1 ∧ v = e.2.1 then e.2.2 else 0)).sum

theorem total_restrict {u : V} {v : W} (hu : u ∈ A) (hv : v ∈ B) :
    total (restrictStream A B xs) u v = total xs u v := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold restrictStream at *
    simp only [List.filter_cons]
    split
    · simp only [total,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
    next no =>
      have ne : ¬ (u = e.1 ∧ v = e.2.1) := by
        rintro ⟨rfl,rfl⟩
        exact no (by simp [hu,hv])
      simp only [total,List.map_cons,List.sum_cons,ite_eq_right ne,zero_add] at ih ⊢
      exact ih


theorem ofStream_entry (u : A) (v : B) :
    (ofStream A B xs).matrix (A.equivFin u) (B.equivFin v) = total xs u v := by
  rw [← total_restrict A B xs u.property v.property]
  unfold total
  conv_rhs => rw [← List.ofFn_get (restrictStream A B xs),List.map_ofFn,List.sum_ofFn]
  simp [matrix,ofStream,Subtype.ext_iff]

theorem stream_length : (restrictStream A B xs).length ≤ xs.length :=
  List.length_filter_le _ _

theorem ofStream_mul [Fintype W] (x : W → ℝ)
    (inside : ∀ u ∈ A, ∀ v, total xs u v ≠ 0 → v ∈ B) :
    (ofStream A B xs).matrix *ᵥ pack B x =
      pack A (fun u => ∑ v, total xs u v * x v) := by
  funext i
  obtain ⟨u,rfl⟩ := A.equivFin.surjective i
  rw [Matrix.mulVec,dotProduct,← B.equivFin.sum_comp]
  simp only [ofStream_entry,pack,Equiv.symm_apply_apply]
  rw [sum_coe_sort B (fun v => total xs u v * x v)]
  apply sum_subset (subset_univ B)
  intro v _ off
  rw [not_not.mp (mt (inside u u.property v) off),zero_mul]

end MatrixAlgorithms.COO

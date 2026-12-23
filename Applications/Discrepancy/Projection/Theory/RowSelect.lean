import Applications.Discrepancy.Projection.Theory.Rows
import Algorithms.Matrix.Elimination.Theory.GaussJordan
import Algorithms.Matrix.Elimination.Theory.Rank

/-!
# Deterministic selection of a rational row basis

The solver visits rows in increasing order. At each visit it tests one
Gram matrix by exact rational elimination. The log records the tested
subsets. DenseRAM verifies the test for each packed subset.
-/

namespace MatrixDiscrepancy.RationalProjector
open Matrix MatrixAlgorithms
variable {n d : ℕ}

namespace RowSelect

variable (J : Matrix (Fin n) (Fin d) ℚ)

def packedRows (s : Finset (Fin n)) : Matrix (Fin s.card) (Fin d) ℚ :=
  (restrictRows J s).submatrix (s.orderIsoOfFin rfl).toEquiv id

def test (s : Finset (Fin n)) : Bool :=
  let M := packedRows J s
  let G := MatrixAlgorithms.Elimination.storeMatrix (M * Mᵀ)
  MatrixAlgorithms.Elimination.nonsingular (MatrixAlgorithms.Elimination.readMatrix G)

theorem test_det (s : Finset (Fin n)) :
    test J s = true ↔ ((packedRows J s) * (packedRows J s)ᵀ).det ≠ 0 := by
  simp only [test, MatrixAlgorithms.Elimination.read_store, MatrixAlgorithms.Elimination.nonsingular_iff, isUnit_iff_ne_zero]

theorem test_iff (s : Finset (Fin n)) :
    test J s = true ↔ LinearIndepOn ℚ J.row (s : Set (Fin n)) := by
  let e := (s.orderIsoOfFin rfl).toEquiv
  let M := restrictRows J s
  have he : packedRows J s * (packedRows J s)ᵀ = (M * Mᵀ).submatrix e e :=
    Matrix.submatrix_mul_equiv M Mᵀ e (Equiv.refl _) e
  rw [test_det, he, Matrix.det_submatrix_equiv_self, row_gram_iff]
  rfl

/-- Processing the tail first enables a simple induction on the log.
The caller reverses the input enumeration once. -/
def run : List (Fin n) → Finset (Fin n) × List (Finset (Fin n))
  | [] => (∅, [])
  | i :: l =>
    let r := run l
    let t := insert i r.1
    (if test J t then t else r.1, t :: r.2)

def select := run J (List.finRange n).reverse

theorem run_spec (l : List (Fin n)) :
    LinearIndepOn ℚ J.row ((run J l).1 : Set (Fin n)) ∧
    (∀ i ∈ l, J.row i ∈ Submodule.span ℚ (J.row '' ((run J l).1 : Set (Fin n)))) ∧
    (run J l).2.length = l.length := by
  induction l with
  | nil => simp [run]
  | cons i l ih =>
    obtain ⟨hi,hs,hc⟩ := ih
    rw [run]
    dsimp only
    split
    next ht =>
      refine ⟨(test_iff _ _).mp ht, ?_, by simp only [List.length_cons, hc]⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact Submodule.subset_span ⟨_, Finset.mem_insert_self _ _, rfl⟩
      · exact Submodule.span_mono (Set.image_mono (show ((run J l).1 : Set (Fin n)) ⊆
          (↑(insert i (run J l).1) : Set (Fin n)) from
            fun _ h => Finset.mem_insert_of_mem h)) (hs j hj)
    next ht =>
      refine ⟨hi, ?_, by simp only [List.length_cons, hc]⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · by_contra hn
        apply ht
        rw [test_iff, Finset.coe_insert, linearIndepOn_insert_iff]
        exact ⟨hi,fun h => False.elim (hn h)⟩
      · exact hs j hj

theorem select_spec :
    LinearIndependent ℚ (restrictRows J (select J).1).row ∧
      Submodule.span ℚ (Set.range (restrictRows J (select J).1).row) =
        Submodule.span ℚ (Set.range J.row) ∧
      (select J).2.length = n := by
  obtain ⟨hi,hs,hc⟩ := run_spec J (List.finRange n).reverse
  refine ⟨hi, ?_, by simpa only [List.length_reverse, List.length_finRange] using! hc⟩
  change Submodule.span ℚ (Set.range ((↑(select J).1 : Set (Fin n)).domRestrict J.row)) = _
  rw [Set.range_domRestrict]
  apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hs i (List.mem_reverse.mpr (List.mem_finRange _))

/-- The exact finite selector supplies the required rows even when the
original constraints are dependent or all zero. -/
theorem rational_column (w : Fin d → ℚ) (hw : ∀ i, 0 < w i)
    (N : ℕ) (hn : 0 < N) (hr : n ≤ N) (hc : d = 2*N)
    (E : Matrix (Fin d) (Fin d) ℚ) (hE : (E.map (Rat.castHom ℝ)).PosSemidef)
    (hdiag : ∀ i, E i i ≤ w i / 64) :
    ∃ i : Fin d, let v := (proj (restrictRows J (select J).1) w).col i
                 v ≠ 0 ∧ J *ᵥ v = 0 ∧ 0 < weight w v ∧
                 v ⬝ᵥ (E *ᵥ v) ≤ weight w v / 32 := by
  obtain ⟨hi,hs,_⟩ := select_spec J
  exact rational_cost_column_of_basis J w (select J).1 hi hs hw N hn
    (by rwa [Fintype.card_fin]) (by rwa [Fintype.card_fin]) E hE hdiag

end RowSelect
end MatrixDiscrepancy.RationalProjector

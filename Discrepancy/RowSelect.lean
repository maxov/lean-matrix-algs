import Discrepancy.Rows
import MatrixAlgorithms.GaussJordan
import MatrixAlgorithms.Banked.Regularity

/-!
# Deterministic selection of a rational row basis

The solver visits rows in increasing order. At each visit it tests one
Gram matrix by exact rational elimination. The log records the tested
subsets. For each subset the dense RAM test starts with its selected
rows packed in row-major order. The sum of these test budgets excludes
selection bookkeeping and packing the rows.
-/

namespace MatrixDiscrepancy.RationalProjector
open Matrix RealRAM
variable {n d : ℕ}

theorem row_gram_iff {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℚ) : (M * Mᵀ).det ≠ 0 ↔ LinearIndependent ℚ M.row := by
  constructor
  · intro h
    have hi := Matrix.vecMul_injective_iff.mpr (Matrix.linearIndependent_rows_of_det_ne_zero h)
    apply Matrix.vecMul_injective_iff.mp
    intro x y he
    apply hi
    simp only [← vecMul_vecMul, he]
  · intro hi
    have hp := gram_pos M (fun _ => 1) hi (fun _ => one_pos)
    simp only [gram, inv_one, diagonal_one, Matrix.mul_one] at hp
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit).ne_zero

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

/-- The RAM returns the same decision as the rational scan, including
rejections and the empty row basis. -/
theorem test_spec (s : Finset (Fin n)) :
    let M := (packedRows J s).map (Rat.castHom ℝ)
    Hoare Dense.gramCheck
      (fun u => u.nat 0 0 = s.card ∧ u.nat 0 1 = d ∧ Holds 7 (Dense.flat M) u)
      (fun t => t.scalar 6 0 = if test J s then 1 else 0) (Dense.gramTime s.card d) := by
  intro M
  let B := packedRows J s
  have hd : (M * Mᵀ).det = ((B * Bᵀ).det : ℝ) := by
    change _ = (Rat.castHom ℝ) (B * Bᵀ).det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
    rfl
  apply (Dense.gramCheck_spec M).post
  intro t ht
  simp only [ht, hd, Rat.cast_eq_zero, test_det, ne_eq, ite_not, B]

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

/-- Sum the budgets of exactly the dense tests requested by the scan. -/
def cost := ((select J).2.map fun s => Dense.gramTime s.card d).sum

theorem cost_bound : (select J).2.length = n ∧ cost J ≤ n * Dense.gramTime n d := by
  have hc := (select_spec J).2.2
  refine ⟨hc, ?_⟩
  unfold cost
  refine (List.sum_le_length_nsmul _ (Dense.gramTime n d) ?_).trans ?_
  · intro x hx
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hx
    have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
    unfold Dense.gramTime
    gcongr
  · rw [List.length_map, hc, smul_eq_mul]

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

import Discrepancy.Charpoly
import Discrepancy.RowSelect
import MatrixAlgorithms.SolvePair
import MatrixAlgorithms.Gram

/-! Machine costs for the packed Gram tests and the two interpolation queries.
Both use the mathematical inputs of the corresponding rational routines. -/
namespace MatrixDiscrepancy
open Matrix MatrixAlgorithms MatrixAlgorithms.Elimination Cslib.GenericRAM

namespace RationalProjector.RowSelect

variable {n d : ℕ} (J : Matrix (Fin n) (Fin d) ℚ)

/-- The RAM returns the same decision as the rational scan, including
rejections and the empty row basis. -/
theorem test_spec (s : Finset (Fin n)) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 8 (s.card^3+s.card^2*d) ≤ w) (hdim : d < 2^w) :
    let M := (packedRows J s).map (Rat.castHom ℝ)
    ExecutesSlice (M := Algebraic.real) w (Dense.gramCheck.program 6)
      (.initList (.inl 0) (Dense.tableEnc.encode ⟨s.card,d,M⟩))
      (Algebraic.encReal.encode (if test J s then 1 else 0)) (Dense.gramTime s.card d) := by
  intro M
  let B := packedRows J s
  have hd : (M * Mᵀ).det = ((B * Bᵀ).det : ℝ) := by
    change _ = (Rat.castHom ℝ) (B * Bᵀ).det
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
    rfl
  have eq : (if test J s then (1 : ℝ) else 0) = success (M * Mᵀ) := by
    simp only [success,hd,Rat.cast_eq_zero,test_det,ne_eq,ite_not,B]
  rw [eq]
  exact Dense.gramCheck_spec M hw hdim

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

end RationalProjector.RowSelect

namespace Gaussian.Exact
variable {n : ℕ}

/-- Interpolate either component once the grid and that sample vector are in memory. -/
theorem interpolate_spec (n : ℕ) (y : Fin (n+1) → ℚ) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 8 (n+1) ≤ w) :
    let f := Rat.castHom ℝ
    ExecutesSlice (M := Algebraic.real) w (solveProgram.program 16)
      (.initList (.inl 0) (rhsEnc.encode ⟨⟨n+1,(gridMatrix n).map f⟩,f ∘ y⟩))
      (vectorEnc.encode (List.ofFn (f ∘ (gaussJordan (gridMatrix n) *ᵥ y))))
      (solveTime (n+1)+10) :=
  solve_cast _ _ (gridMatrix_unit n) y hw

/-- Starting with the grid and the two sample components, return both components
of every coefficient. The second solve reuses the first inverse. -/
theorem coefficients_spec (A : Table n) {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 (n+1) ≤ w) :
    let f := Rat.castHom ℝ
    let a : Two := ⟨⟨⟨n+1,(gridMatrix n).map f⟩,fun i => f (samples A)[i].1⟩,
      fun i => f (samples A)[i].2⟩
    ExecutesSlice (M := Algebraic.real) w (pairProgram.program 23)
      (.initList (.inl 0) (twoEnc.encode a))
      (resultEnc.encode (List.ofFn fun i : Fin (n+1) => f (coeffRun A)[i].1,
        List.ofFn fun i : Fin (n+1) => f (coeffRun A)[i].2)) (pairTime (n+1)+1) := by
  intro f a
  have eq : solutions a =
      (List.ofFn fun i : Fin (n+1) => f (coeffRun A)[i].1,
       List.ofFn fun i : Fin (n+1) => f (coeffRun A)[i].2) := by
    simp [coeffRun,read_store,-List.ofFn_succ]
    exact Prod.ext
      (congrArg List.ofFn (solve_map _ f (gridMatrix_unit n) (fun i => (samples A)[i].1)).symm)
      (congrArg List.ofFn (solve_map _ f (gridMatrix_unit n) (fun i => (samples A)[i].2)).symm)
  rw [← eq]
  exact pair_run (a := a) hw

end Gaussian.Exact
end MatrixDiscrepancy

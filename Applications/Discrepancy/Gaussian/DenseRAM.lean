import Applications.Discrepancy.Gaussian.Theory.Charpoly
import Applications.Discrepancy.Projection.Theory.RowSelect
import Algorithms.Matrix.Rational.Matrix

/-! Machine costs for the packed Gram tests and the two interpolation queries.
Both use the mathematical inputs of the corresponding rational routines. -/
namespace MatrixDiscrepancy
open Matrix MatrixAlgorithms MatrixAlgorithms.Elimination Cslib.GenericRAM
open RAMLib.Algebraic.Rational

namespace RationalProjector.RowSelect

variable {n d : ℕ} (J : Matrix (Fin n) (Fin d) ℚ)

/-- The RAM returns the same decision as the rational scan, including
rejections and the empty row basis. -/
theorem test_spec (s : Finset (Fin n)) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 8 (s.card^3+s.card^2*d) ≤ w) (hdim : d < 2^w) :
    ExecutesSlice w ((Dense.gramCheck.program 6).map lower)
      (.initList (.inl 0) ((Dense.tableEnc ℚ).encode ⟨s.card,d,packedRows J s⟩))
      (scalar.encode (if test J s then 1 else 0)) (Dense.gramTime s.card d) := by
  have run := Rational.gram_time ⟨s.card,d,packedRows J s⟩ hw hdim
  simpa only [Rational.independent,test_det,ne_eq,ite_not] using run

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
    ExecutesSlice w ((solveProgram.program 16).map lower)
      (.initList (.inl 0) ((rhsEnc ℚ).encode ⟨⟨n+1,gridMatrix n⟩,y⟩))
      (vector.encode (List.ofFn (gaussJordan (gridMatrix n) *ᵥ y))) (solveTime (n+1)+10) := by
  rw [gaussJordan_eq]
  exact Rational.solve_time ⟨⟨n+1,gridMatrix n⟩,y⟩ hw

/-- Starting with the grid and the two sample components, return both components
of every coefficient. The second solve reuses the first inverse. -/
theorem coefficients_spec (A : Table n) {w : ℕ} (hw : Cslib.WordRAM.logWidth 8 (n+1) ≤ w) :
    let a : Two ℚ := ⟨⟨⟨n+1,gridMatrix n⟩,fun i => (samples A)[i].1⟩,
      fun i => (samples A)[i].2⟩
    ExecutesSlice w ((pairProgram.program 23).map lower)
      (.initList (.inl 0) ((twoEnc ℚ).encode a))
      (Rational.pairEnc.encode (List.ofFn fun i : Fin (n+1) => (coeffRun A)[i].1,
        List.ofFn fun i : Fin (n+1) => (coeffRun A)[i].2)) (pairTime (n+1)+1) := by
  intro a
  have run := Rational.pair_time a hw
  simpa [a,solutions,solution,coeffRun,read_store,gaussJordan_eq,-List.ofFn_succ] using run

end Gaussian.Exact
end MatrixDiscrepancy

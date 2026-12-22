import Algorithms.Laplacian.Schur.Theory.ExactFactor

/-! Safe stored pivots for a complete elimination. At a zero pivot
compatibility forces the transformed RHS to vanish. -/
namespace GraphAlgorithms.Schur
noncomputable section
open MatrixAlgorithms (Vec)
open MatrixAlgorithms.SparseFactor Matrix
variable {n : ℕ} {A : Mat n} {b : Vec n}

def order (n : ℕ) := List.finRange n

theorem complete (n : ℕ) : Complete (order n) := List.mem_finRange

def raw (A : Mat n) := build A (order n)

def safe (z : ℝ) := if z = 0 then 1 else z

theorem safe_pos {z : ℝ} (hz : 0 ≤ z) : 0 < safe z := by
  unfold safe
  split
  · exact one_pos
  · exact lt_of_le_of_ne hz (Ne.symm ‹_›)

def packed (h : Network A) : Factor n :=
  ⟨(raw A).ops,fun i => safe (pivots (raw A) i),
    fun i => safe_pos ((build_network h (order n)).diag i)⟩

theorem packed_length (h : Network A) : (packed h).ops.length ≤ n*n := by
  simpa [packed, raw, order] using length_bound A (order n)

theorem packed_eq (h : Network A) (pos : Strict A) : packed h = factor h pos (order n) := by
  have eq : (fun i => safe (pivots (raw A) i)) = pivots (raw A) := by
    funext i
    exact ite_eq_right (positive h pos (order n) i).ne'
  unfold packed factor
  exact Factor.mk.injEq .. |>.mpr ⟨rfl,eq⟩

theorem packed_good (h : Network A) (pos : Strict A) : Good (packed h) A := by
  rw [packed_eq h pos]
  exact good h pos (complete n)

theorem packed_solve (h : Network A) (pos : Strict A) (b : Vec n) :
    A *ᵥ correct (packed h) b = b := by
  rw [packed_eq h pos]
  exact solve h pos (complete n) b

theorem packed_consistent (h : Network A) (hb : ∃ z, A *ᵥ z = b) :
    A *ᵥ correct (packed h) b = b := by
  have solved := solve_consistent h (complete n) hb
  have compat := (solve_iff h (complete n) b).mp solved
  have eq : divide (packed h).pivot (MatrixAlgorithms.SparseFactor.run (raw A).ops b) =
      divide (pivots (raw A)) (MatrixAlgorithms.SparseFactor.run (raw A).ops b) := by
    funext i
    change _ / safe (pivots (raw A) i) = _ / pivots (raw A) i
    by_cases hz : pivots (raw A) i = 0
    · have zero : MatrixAlgorithms.SparseFactor.run (raw A).ops b i = 0 := compat i hz
      simp [zero]
    rw [safe,ite_eq_right hz]
  unfold correct
  rw [show (packed h).ops = (raw A).ops from rfl,eq]
  exact solved

end
end GraphAlgorithms.Schur

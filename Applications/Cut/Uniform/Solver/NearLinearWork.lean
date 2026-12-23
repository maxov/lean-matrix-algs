import Algorithms.Laplacian.Variants.Shifted.NearLinear
import Applications.Cut.Uniform.Solver.NearLinearTrial

/-! Simplify the actual step bound, including initialization, all
indirect accesses, and the final acceptance test. -/
namespace UniformCut.RAM
noncomputable section
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim.Incidence Cslib.GenericRAM GraphAlgorithms.Elim MatrixAlgorithms.SparseFactor Asymptotics
variable {n m k p : ℕ}

def nearWork (n m k p : ℕ) :=
  let h := levels (m+n) k
  (m+n+1) * h^3 * (h+p)

def checkedLimit (n m k p : ℕ) :=
  solveLimit n m (logCopies n k) k p + Machine.overhead n m

theorem allowance_le (n m r k p : ℕ) : allowance n m r p ≤ solveLimit n m r k p := by
  have q : drawAllowance n m r ≤ drawLimit n m r k := by
    unfold drawAllowance drawLimit levels
    rw [mul_assoc 2]
    exact Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)
  unfold allowance solveLimit queryTime Refinement.cost Refinement.stepCost
  dsimp only
  gcongr

theorem search_depth (n m k : ℕ) :
    Nat.clog 2 ((m+n)*logCopies n k) ≤ 13 * levels (m+n) k :=
  Machine.search_depth n m k

theorem checkedLimit_le (n m k p : ℕ) : checkedLimit n m k p ≤ 16000000 * nearWork n m k p :=
  Machine.workLimit_le n m k p

theorem near_bigO {ι : Type} (f : Filter ι) (n m k p : ι → ℕ) :
    (fun i => (checkedLimit (n i) (m i) (k i) (p i) : ℝ)) =O[f]
      (fun i => (nearWork (n i) (m i) (k i) (p i) : ℝ)) :=
  by
    apply IsBigO.of_bound (16000000 : ℝ)
    filter_upwards with i
    simp only [Real.norm_natCast]
    exact_mod_cast checkedLimit_le (n i) (m i) (k i) (p i)

theorem expected_near (G : GraphAlgorithms.Graph n m) (d rhs : Vec n) (pos : ∀ i, 0 < d i)
    (B : Bins) (τ : ℝ) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 12 (Machine.scale n m (logCopies n k) p) ≤ w) :
    ∃ steps : Supply (n+1) ((m+n)*logCopies n k) → ℕ,
      (∀ u, Returns (Machine.request G d pos (logCopies_pos n k) rhs p u) τ w (steps u)) ∧
      trial B G d pos (logCopies_pos n k) (fun u => (steps u : ℝ)) ≤
        16000000 * (nearWork n m k p : ℝ) := by
  obtain ⟨steps,run,avg⟩ := expected_checked G B pos (logCopies_pos n k) rhs τ hw
  refine ⟨steps,run,avg.trans ?_⟩
  have le := (Nat.add_le_add_right (allowance_le n m (logCopies n k) k p)
    (Machine.overhead n m)).trans (checkedLimit_le n m k p)
  exact_mod_cast le

end
end UniformCut.RAM

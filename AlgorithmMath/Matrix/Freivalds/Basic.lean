import AlgorithmMath.Matrix.RowMajor.Basic
import AlgorithmMath.Foundations.Probability.Rejection
import CslibFrontier.Algorithms.Lean.Freivalds
import CslibFrontier.Foundations.Data.BitString.List

/-! Checking a product with a supplied tape. Frontier's rejection decoder
stops at the first counterexample. Exhaustion means acceptance. -/

namespace MatrixAlgorithms.Freivalds
noncomputable section
open Cslib Cslib.Probability MatrixAlgorithms.Dense
open scoped ENNReal Matrix

variable {n : ℕ} (A B C : Mat n n)

def vector (n : ℕ) (l : List Bool) : Vec n := bit ∘ BitString.ofList n l

def test : BlockRejectionSpec Unit where
  width := n
  attempt l := if Algorithms.Lean.Freivalds.check A B C (vector n l) then none else some ()

def accepts (k : ℕ) (l : List Bool) := ((test A B C).decodeTrials k l).isNone
def rounds := RAMLib.Tape.blocks (test A B C)

theorem complete (eq : A * B = C) (k : ℕ) (l : List Bool) : accepts A B C k l = true := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    unfold accepts
    rw [BlockRejectionSpec.decodeTrials_succ]
    simpa [test,eq,accepts] using ih (l.drop n)

/-- The one-block bound comes from Frontier's ring-valued Freivalds theorem. -/
theorem single (ne : A * B ≠ C) : (test A B C).rejectProb ≤ 1/2 := by
  let f := (test A B C).attempt ∘ (List.ofFn (n := n) (α := Bool))
  have coins : (test A B C).singleLaw = (PMF.uniformOfFintype (Fin n → Bool)).map f := by
    unfold BlockRejectionSpec.singleLaw BitString.uniformList
    rw [PMF.map_comp]; rfl
  rw [BlockRejectionSpec.rejectProb,coins,← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  have e : f ⁻¹' {none} = {x | (A * B) *ᵥ (bit ∘ x) = C *ᵥ (bit ∘ x)} := by
    ext x
    simp [f,test,vector]
  rw [e]
  simpa using toOuterMeasure_mulVec_eq_le (S := Bool) (e := bit) injective_mul_bit ne

variable {k len : ℕ} {m : ProbComp (List Bool)}

theorem acceptance (fair : m.eval = BitString.uniformList len) (enough : k*n ≤ len) :
    m.eval.map (accepts A B C k) true = (test A B C).rejectProb^k := by
  rw [← BlockRejectionSpec.runTrials_none,
    ← RAMLib.Tape.law (test A B C) fair (k := k) enough,PMF.map_apply,PMF.map_apply]
  apply tsum_congr
  intro l
  unfold accepts
  cases (test A B C).decodeTrials k l <;> simp

theorem sound (ne : A * B ≠ C)
    (fair : m.eval = BitString.uniformList len) (enough : k*n ≤ len) :
    m.eval.map (accepts A B C k) true ≤ (1/2 : ℝ≥0∞)^k := by
  rw [acceptance _ _ _ fair enough]
  exact pow_le_pow_left (single A B C ne) _

theorem mean_rounds (ne : A * B ≠ C)
    (fair : m.eval = BitString.uniformList len) (enough : k*n ≤ len) :
    m.expect (fun l => (rounds A B C k l : ℝ≥0∞)) ≤ 2 :=
  RAMLib.Tape.mean_le_two (test A B C) fair enough (single A B C ne)

end
end MatrixAlgorithms.Freivalds

import Algorithms.Matrix.Freivalds.Work
import Algorithms.Machine.Randomness.Sampling.Tape

/-! The instruction budget, cursor and Boolean result are observations of
one execution. For a false product, the expected budget is independent
of the cap on supplied trials. -/
namespace MatrixAlgorithms.Freivalds
noncomputable section
open Cslib GenericRAM GenericRAM.Algebraic
open scoped ENNReal
variable {n k len w : ℕ} {m : ProbComp (List Bool)} (A B C : Dense.Mat n n)

theorem realization (fair : m.eval = BitString.uniformList len) (enough : k*n ≤ len)
    (hw : WordRAM.logWidth 8 (n*n+n+k+len+1) ≤ w) :
    (∀ l ∈ m.support, ∃ h : k*n ≤ l.length, ∃ j,
      ExecutesSlice (M := real) w (program.program 18)
        (.initList (.inl 0) (enc.encode ⟨n,k,A,B,C,l,h⟩)) (encBool.encode (accepts A B C k l)) j ∧
      j ≤ rounds A B C k l * fee n + 20 ∧ rounds A B C k l * n ≤ k*n) ∧
    (A * B = C → ∀ l, accepts A B C k l = true) ∧
    (A * B ≠ C → m.eval.map (accepts A B C k) true ≤ (1/2 : ℝ≥0∞)^k) := by
  refine ⟨?_,fun eq => complete A B C eq k,fun ne => sound A B C ne fair enough⟩
  intro l hl
  rw [← ProbComp.support_eval,fair,BitString.mem_support_uniformList_iff] at hl
  subst len
  let x : Input := ⟨n,k,A,B,C,l,enough⟩
  obtain ⟨j,run,bound⟩ := executes (x := x) hw
  exact ⟨enough,j,run,bound,(cap x).2.1⟩

theorem expected (ne : A * B ≠ C) (fair : m.eval = BitString.uniformList len) (enough : k*n ≤ len) :
    m.expect (fun l => ↑(rounds A B C k l * n)) ≤ 2 * (n : ℝ≥0∞) ∧
    m.expect (fun l => ↑(rounds A B C k l * fee n + 20)) ≤ 2 * (fee n : ℝ≥0∞) + 20 := by
  have avg := mean_rounds A B C ne fair enough
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ProbComp.expect_add_const,
    ProbComp.expect_mul_right]
  exact ⟨mul_le_mul_left avg _,add_le_add (mul_le_mul_left avg _) le_rfl⟩

/-- Changing bits beyond the cursor preserves the decision and the round count. -/
theorem same_prefix {l r : List Bool} (h : l.take (rounds A B C k l * n) =
    r.take (rounds A B C k l * n)) :
    accepts A B C k l = accepts A B C k r ∧ rounds A B C k l = rounds A B C k r := by
  have e := RAMLib.Tape.prefix_eq (test A B C) k l r h
  exact ⟨congrArg Option.isNone e.2,e.1⟩

end
end MatrixAlgorithms.Freivalds

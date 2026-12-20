import MatrixAlgorithms.RichardsonWork

namespace MatrixAlgorithms.Richardson
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

/-- With zero iterations even an arbitrary nonzero initial iterate must be returned intact. -/
theorem zero_steps (a : Input) (hk : a.k = 0) {w : ℕ}
    (hw : Cslib.WordRAM.logWidth 8 a.n ≤ w) (fit : InputFits w (enc.encode a)) :
    ∃ n, ExecutesSlice (M := real) w (program.program 0) (.initList (.inl 0) (enc.encode a))
      (vectorEnc.encode (List.ofFn a.x)) n ∧ n ≤ 22 := by
  simpa only [solve, richardson, budget, hk, Function.iterate_zero_apply, Nat.zero_mul, Nat.add_zero]
    using solve_run a hw fit

/-- Two half steps for the scalar identity system take 0 to 2 to 3. -/
def small : Input := ⟨1, 1, ![0], ![4], 1/2, 2⟩

example : ∃ n, ExecutesSlice (M := real) 8 (program.program 0)
    (.initList (.inl 0) (enc.encode small)) [.inl 1, .inr 3] n ∧ n ≤ 160 := by
  have result : solve small = [3] := by
    change List.ofFn (step small (step small small.x)) = _
    unfold step small
    norm_num [List.ofFn_succ, Matrix.one_mulVec]
  have fit : InputFits 8 (enc.encode small) := by
    change InputFits 8 ([.inl 1, .inr 0, .inl 1, .inl 1, .inr 1,
      .inl 1, .inr 4, .inr (1/2), .inl 2] : Cells)
    simp [InputFits, admissible]
  have h := solve_run small (by decide) fit
  rw [result] at h
  exact h

end
end MatrixAlgorithms.Richardson

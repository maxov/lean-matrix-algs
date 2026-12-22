import Algorithms.Matrix.Freivalds.Supply

/-! The verifier starts on the supplier's final memory, even with no trials.
The unused suffix of the generator's memory starts dirty. -/
namespace MatrixAlgorithms.Freivalds
noncomputable section
open Cslib GenericRAM GenericRAM.Algebraic RAMLib
open scoped ENNReal

private def buffer (n : ℕ) : WordRAM.Data 7 := ⟨fun _ => 0,fun i => if i = 0 then n else 37⟩

example : (Tape.run 32 2 (buffer 2)).eval.map
    (decision (n := 1) 0 0 1 2) true ≤ (1/2 : ℝ≥0∞)^2 :=
  (supplied (n := 1) 0 0 1 (k := 2) (w := 32) (s := buffer 2) rfl rfl (by decide)).2.2.2.2
    (by simp)

example (cfg : WordRAM.RandCfg 7) (hc : cfg ∈ (Tape.run 16 0 (buffer 0)).support) :
    ∃ t, cfg = .halted 0 t ∧ ∃ j, ExecutesSlice (M := real) 16 (program.program 18)
      ⟨0,Tape.shared (prefixCells (n := 1) 0 0 1 0) t⟩ [.inl 1] j ∧ j + 7 ≤ 27 := by
  obtain ⟨t,halt,_,j,exec,budget,cap⟩ :=
    (supplied (n := 1) 0 0 1 (k := 0) (w := 16) (s := buffer 0) rfl rfl (by decide)).2.2.1 cfg hc
  exact ⟨t,halt,j,exec,budget.trans cap⟩

end
end MatrixAlgorithms.Freivalds

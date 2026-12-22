import Algorithms.Laplacian.Solve.Smoothing.Work
import Mathlib.Tactic.FinCases

namespace GraphAlgorithms.Smoothing.Checks
open Matrix MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open GraphAlgorithms.Iteration
noncomputable section

def edge : Graph 2 1 := ⟨![0], ![1], ![1], fun i => by fin_cases i; norm_num⟩

theorem step_bound : bound edge = 3 := by
  have deg : ∀ i, edge.degree i = 1 := by
    intro i; fin_cases i <;> norm_num [Graph.degree, Graph.gather, edge, Fin.sum_univ_one]
  have peak : IsGreatest (Set.range edge.degree) 1 := by
    refine ⟨⟨0, deg _⟩, ?_⟩
    rintro _ ⟨i,rfl⟩
    exact (deg i).le
  rw [bound, maxDegree, peak.csSup_eq]
  norm_num

/-- The antisymmetric mode on a unit edge reaches the optimizer in one
step when the algorithm computes its own step size. -/
theorem one_step :
    iterate edge ![1,-1] (bound edge) 1 = ![1/3,-1/3] ∧
    ∀ z, objective edge ![1,-1] ![1/3,-1/3] ≤ objective edge ![1,-1] z := by
  constructor
  · rw [step_bound, iterate, iterate, step, mulVec_zero]
    ext i; fin_cases i <;> norm_num
  · rw [minimizer_iff, add_mulVec, one_mulVec, Graph.lap_apply, Graph.transpose_apply]
    ext i; fin_cases i <;> norm_num [Graph.gather, Graph.flux, edge, Fin.sum_univ_one]

def pair : Input := ⟨2,1,edge,![1,-1],1⟩

theorem one_step_ram :
    ∃ t, ExecutesSlice (M := real) 32 (program.program 21)
      (.initList (.inl 0) (enc.encode pair)) (vectorEnc.encode [1/3,-1/3]) t ∧ t ≤ 207 := by
  have fit : InputFits 32 (enc.encode pair) := by
    refine ⟨by decide,?_⟩
    change ∀ v ∈ ([.inl 1,.inl 0,.inl 1,.inl 1,.inl 1,.inr 1,.inl 2,.inr 1,.inr (-1),.inl 1] :
      Cells), admissible 32 v = true
    simp [admissible]
  have ans : result pair = [1/3,-1/3] := by
    change List.ofFn (iterate edge ![1,-1] (bound edge) 1) = _
    rw [one_step.1]
    rfl
  have h := program_run pair (by decide : Cslib.WordRAM.logWidth 8 (size pair) ≤ 32) fit
  rw [ans] at h
  exact h

/-- Arbitrary trailing memory is safe even with zero vertices. -/
theorem empty_setup (G : Graph 0 0) (s : D) (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (enc.encode ⟨0,0,G,0,0⟩)) :
    ∃ t, ExecWithin (M := real) 8 program s t 48 ∧ slice 21 vectorEnc 8 [] t ∧ t.regs 15 = .inr 1 := by
  obtain ⟨t,run,answer,rate,_⟩ := program_spec ⟨0,0,G,0,0⟩ zero cells
    (w := 8) (by change 6 < (2:ℕ)^8; decide) (Nat.two_pow_pos 8)
  exact ⟨t,run,answer,by simpa [bound,maxDegree] using rate⟩

end
end GraphAlgorithms.Smoothing.Checks

import Algorithms.Laplacian.Solve.Solver.Projection
import Mathlib.Tactic.FinCases

/-! For a projection Laplacian the residual itself is an exact correction.
The range condition still matters, since these Laplacians can be singular. -/
namespace GraphAlgorithms.Solver.Checks
open MatrixAlgorithms MatrixAlgorithms.Operator MatrixAlgorithms.Kernel GraphAlgorithms.Iteration
open Matrix Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

-- Retain the qualified name used by older test clients.
def projection : Solver := GraphAlgorithms.Solver.projection

def half : Graph 2 1 := ⟨![0], ![1], ![1/2], fun i => by fin_cases i; norm_num⟩

theorem half_apply (v : Vec 2) :
    half.lap *ᵥ v = ![(v 0 - v 1)/2, (v 1 - v 0)/2] := by
  rw [Graph.lap_apply,Graph.transpose_apply]
  ext i
  fin_cases i <;> norm_num [Graph.gather,Graph.flux,half,Fin.sum_univ_one] <;> ring

def pair : Input := ⟨2,1,half,![1,-1],2⟩

theorem supported : projection.valid pair := by
  constructor
  · change ∀ v, half.lap *ᵥ (half.lap *ᵥ v) = half.lap *ᵥ v
    intro v
    rw [half_apply,half_apply]
    ext i
    fin_cases i <;> norm_num <;> ring
  · refine ⟨![2,0],?_⟩
    change half.lap *ᵥ ![2,0] = ![1,-1]
    rw [half_apply]
    norm_num

/-- A second query after reaching a solution processes a zero residual. -/
theorem two_steps :
    ∃ t, ExecutesSlice (M := real) 8 (projection.program.program 21)
      (.initList (.inl 0) (enc.encode pair)) (vectorEnc.encode [1,-1]) t ∧ t ≤ 325 := by
  obtain ⟨_,⟨_,le,run⟩,ans,_⟩ := projection.program_spec pair supported rfl
    (initial_slice _) (w := 8) (by decide) (by decide)
  have same : half.lap *ᵥ ![1,-1] = ![1,-1] := by rw [half_apply]; norm_num
  have sol : projection.approx pair.G pair.x pair.k = ![1,-1] := by
    change projection.approx half ![1,-1] 2 = _
    rw [Correction.approx,Correction.approx,Correction.approx,Correction.next,Correction.next,
      mulVec_zero,sub_zero,zero_add]
    change ![1,-1] + (![1,-1] - half.lap *ᵥ ![1,-1]) = _
    rw [same,sub_self,add_zero]
  rw [sol] at ans
  exact ⟨_,ans.halt run (by decide), Nat.succ_le_succ le⟩

attribute [deprecated GraphAlgorithms.Solver.projection (since := "2026-12-21")] projection

end
end GraphAlgorithms.Solver.Checks

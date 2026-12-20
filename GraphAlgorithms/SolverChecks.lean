import GraphAlgorithms.SolverWork
import Mathlib.Tactic.FinCases

/-! For a projection Laplacian the residual itself is an exact correction.
The range condition still matters, since these Laplacians can be singular. -/
namespace GraphAlgorithms.Solver.Checks
open MatrixAlgorithms MatrixAlgorithms.Operator MatrixAlgorithms.Kernel GraphAlgorithms.Iteration
open Matrix Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

def projection : Solver where
  supports G := ∀ v, G.lap *ᵥ (G.lap *ᵥ v) = G.lap *ᵥ v
  answer _ x := x
  contracts G ok v := by
    have hz : G.energy (G.lap *ᵥ v - v) = 0 := by
      rw [Graph.energy,mulVec_sub,ok,sub_self,dotProduct_zero]
    rw [Graph.seminorm,hz,Real.sqrt_zero]
    exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  prepare := .skip
  query := .seq (point 14 20 22) (Kernel.copy 5)
  prepTime _ := 0
  queryTime {n _} _ := 7*n+6
  scratch _ := 0
  ready _ _ := True
  stable := by intros; trivial
  setup := by
    intro z w s _ _ _
    exact ⟨s,⟨0,le_rfl,.skip⟩,fun _ _ => rfl,fun _ _ => rfl,trivial⟩
  call := by
    intro z w s _ h _ _ x v _ residual
    have enough : correction z + z.n < 2^w := h.space
    have eq : correction z = image z+z.n := rfl
    obtain ⟨d,move,head,r,l,_,mem⟩ := point_spec h.toHeader h.rows h.img h.ans
      (by decide) (by decide) (by omega : z.n < 2^w) (by omega) (by omega)
    obtain ⟨t,cp,_,out,_,frame⟩ := copy_spec (z := fun i => .inr ((z.G.lap *ᵥ v) i))
      head l r (by decide) (by omega : z.n < 2^w) enough.le (by omega) (.inl eq.ge)
      (fun i => (congrFun mem _).trans (residual i)) (fun _ => rfl)
    have run := (move.seq cp).within
    exact ⟨_,run.mono (by omega),preserves run (show saves (.seq (point 14 20 22) (Kernel.copy 5)) from by decide),
      fun j hj => (frame _ hj).trans (congrFun mem _),trivial,out⟩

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

end
end GraphAlgorithms.Solver.Checks

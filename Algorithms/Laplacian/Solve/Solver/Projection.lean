import Algorithms.Laplacian.Solve.Solver.Work

/-! For a projection Laplacian the residual itself is an exact correction.
The range condition still matters, since these Laplacians can be singular. -/
namespace GraphAlgorithms.Solver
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

end
end GraphAlgorithms.Solver

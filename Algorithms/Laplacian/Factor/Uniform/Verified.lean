import Algorithms.Laplacian.Factor.Uniform.Factor
import Algorithms.Laplacian.Execution.Guarantee

/-! Observable correctness of the uniform factorization program. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online MatrixAlgorithms.SparseFactor
open Filter Topology
noncomputable section
variable {n m r k p : ℕ} {G : Graph n m} {b : Vec n}
    {src : Online.Source} {δ η ε : ℝ} {hr : 0 < r} {plan : Plan}
    {code : Flat.Block 24} {ret backup : Reg} {x : Flat.State 24}
    {rep : Discrete.Result (n+1) → Flat.Exit 24 → Prop} {valid accurate : Flat.Exit 24 → Prop}

theorem factor_verified (G : Graph n m) (hr : 0 < r) (acc : Accuracy n r k η) (nn : 0 ≤ δ)
    (hw : Cslib.WordRAM.logWidth 8 (volume n m r) ≤ src.width)
    (space : Space src (n+1) ((m+n)*r) δ) (fit : factor.size < 2^src.width)
    (fallback : Fallback.Fits src n) :
    Verified G hr src k η δ (factorPlan src n m r) factor 7 0 (entry G 0 0 r src)
      (FactorRep src.width) (HasFactor n src.width) (GoodFactor G η src.width) := by
  refine ⟨acc,factor_spec G 0 0 hr acc nn hw space fit,fallback,
    ⟨_,Fallback.factor fallback⟩,?_,?_⟩
  · rintro z a ⟨F,_,_,out⟩; exact ⟨F,out⟩
  rintro z a ⟨F,h,_,out⟩ good
  exact ⟨F,out,Laplacian.factor_approx G h good⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

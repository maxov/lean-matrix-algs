import Algorithms.Laplacian.Solve.Program
import Algorithms.Laplacian.Execution.Guarantee

/-! Observable correctness of the uniform solve program. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online MatrixAlgorithms.SparseFactor
open Filter Topology
noncomputable section
variable {n m r k p : ℕ} {G : Graph n m} {b : Vec n}
    {src : Online.Source} {δ η ε : ℝ} {hr : 0 < r} {plan : Plan}
    {code : Flat.Block 24} {ret backup : Reg} {x : Flat.State 24}
    {rep : Discrete.Result (n+1) → Flat.Exit 24 → Prop} {valid accurate : Flat.Exit 24 → Prop}

def HasAnswer (n w : ℕ) (out : Flat.Exit 24) :=
  ∃ y : Vec n, Returns w out (vectorEnc.encode (List.ofFn y))

def GoodAnswer (G : Graph n m) (b : Vec n) (ε : ℝ) (w : ℕ) (out : Flat.Exit 24) :=
  ∃ y : Vec n, Returns w out (vectorEnc.encode (List.ofFn y)) ∧ G.Relative b y ε

theorem solve_verified (G : Graph n m) (b : Vec n) (hr : 0 < r)
    (acc : Accuracy n r k (1/2)) (bits : ((2:ℝ)^p)⁻¹ ≤ ε) (nn : 0 ≤ δ)
    (hw : Cslib.WordRAM.logWidth 12 (scale n m r p) ≤ src.width)
    (space : Space src (n+1) ((m+n)*r) δ) (fit : solve.size < 2^src.width)
    (fallback : Fallback.Fits src n) :
    Verified G hr src k (1/2) δ (solvePlan src n m r p) solve 17 4 (entry G b p r src)
      (SolveRep G b p src.width) (HasAnswer n src.width) (GoodAnswer G b ε src.width) := by
  refine ⟨acc,solve_spec G b p hr acc nn hw space fit,fallback,⟨_,Fallback.vector fallback⟩,?_,?_⟩
  · rintro z a ⟨F,_,_,out⟩; exact ⟨_,out⟩
  rintro z a ⟨F,h,_,out⟩ good
  refine ⟨_,out,fun y hy => ?_⟩
  exact (Laplacian.answer_relative G b p (Laplacian.factor_approx G h good) y hy).trans
    (mul_le_mul_of_nonneg_right bits (Real.sqrt_nonneg _))

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

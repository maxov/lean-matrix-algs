import Algorithms.Solvers.Richardson.Program

/-! Alternate two preconditioners for Ax = b, recomputing the residual
between corrections. Each pair is one iteration with R + S(I - AR).
The encoded request carries two copies each of A and R. The time bound
begins at that encoding, includes the vector moves, and ends at halt. -/

namespace Examples.Alternating
open MatrixAlgorithms MatrixAlgorithms.Operator
noncomputable section

variable {F G H : Shape} (A : Plan F) (R : Plan G) (S : Plan H)
  {n : ℕ} (a : F n n) (r : G n n) (s : H n n) (x b : Vec n) (k : ℕ)

-- Use only public rules, including for the compound preconditioner.
attribute [local irreducible] Plan.comp Plan.add Plan.scale Plan.shift
  Solver.solve Solver.Fits Solver.ReturnsWithin

/-- The second correction sees the residual left by the first one. -/
def pair := R.add (S.comp (A.comp R).scale.shift)

abbrev ScaledProduct (F G : Shape) : Shape := fun m n => ℝ × Chain F G m n
abbrev Residual (F G : Shape) : Shape :=
  fun m n => ScaledProduct F G m n × ℝ × PLift (m = n)

abbrev request : Preconditioned.Input F (fun m n => G m n × Chain H (Residual F G) m n) :=
  let residual := shiftInput (F := ScaledProduct F G) (-1,Chain.of a r) 1
  ⟨n,a,(r,Chain.of s residual),x,b,1,k⟩

def sweep (L P : Vec n →ₗ[ℝ] Vec n) (v : Vec n) := v + P (b - L v)

local notation "L" => A.action a
local notation "P" => R.action r
local notation "Q" => S.action s
local notation "cycle" => sweep b L Q ∘ sweep b L P
local notation "job" => request a r s x b k

theorem correct {w T U V : ℕ}
    (fit : Solver.Fits A (pair A R S) job w)
    (left : ∀ v, A.cost a v ≤ T) (first : ∀ v, R.cost r v ≤ U)
    (second : ∀ v, S.cost s v ≤ V) :
    Solver.solve A (pair A R S) job = List.ofFn (cycle^[k] x) ∧
    Solver.ReturnsWithin A (pair A R S) job w (k*(2*T+2*U+V+78*n+326)+23) := by
  have price (v : Vec n) : (pair A R S).cost (job).d v ≤ T+2*U+V+57*n+293 := by
    simp only [pair,request,Chain.of,shiftInput,Plan.cost_add,Plan.cost_comp,
      Plan.cost_scale,Plan.cost_shift]
    grind
  have step : (fun v : Vec n => v + (pair A R S).action (job).d (b - L v)) = cycle := by
    funext v
    simp only [pair,request,Plan.action_add,Plan.action_comp,Plan.action_shift,Plan.action_scale,
      Chain.of,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.id_apply,
      neg_one_smul,one_smul,Function.comp_apply,sweep,map_add,map_sub,map_neg]
    abel
  obtain ⟨output,time⟩ := Solver.correction A (pair A R S) job fit rfl left price
  rw [step] at output
  rw [show 2*T+2*U+V+78*n+326 = T+(T+2*U+V+57*n+293)+21*n+33 by omega]
  exact ⟨output,time⟩

/-- The two preconditioners may have different contraction factors.
Neither contract is needed to execute the program or bound its cost. -/
theorem error (target : Vec n) (sol : L target = b) {ρ σ : ℝ}
    (first : Richardson.Contract L P 1 ρ) (second : Richardson.Contract L Q 1 σ) :
    Richardson.l2 (cycle^[k] x - target) ≤ (σ*ρ)^k * Richardson.l2 (x-target) := by
  have shrink (D : Vec n →ₗ[ℝ] Vec n) {c : ℝ} (h : Richardson.Contract L D 1 c) (v : Vec n) :
      Richardson.l2 (sweep b L D v - target) ≤ c * Richardson.l2 (v-target) := by
    simpa only [richardson,Function.iterate_one,one_smul,pow_one,sweep] using
      Richardson.convergence L D b v target 1 c sol h 1
  induction k with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc,mul_assoc]
    exact (shrink Q second _).trans (mul_le_mul_of_nonneg_left
      ((shrink P first _).trans (mul_le_mul_of_nonneg_left ih first.1)) second.1)

end
end Examples.Alternating

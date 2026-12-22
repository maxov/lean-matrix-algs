import Algorithms.Laplacian.Solve.Theory.Pseudoinverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! On a connected graph a correction operator may select an arbitrary
constant offset. Centering its input and output gives a canonical
pseudoinverse and identifies every refinement iterate. -/
namespace GraphAlgorithms.Graph
open Matrix MatrixAlgorithms Finset
noncomputable section
variable {n m : ℕ} {G : Graph n m} {Z : Matrix (Fin n) (Fin n) ℝ}
    {R : Vec n →ₗ[ℝ] Vec n}

def projected (R : Vec n →ₗ[ℝ] Vec n) :=
  LinearMap.toMatrix' ((2:ℝ) • ((centering n).mulVecLin.comp
    (R.comp (centering n).mulVecLin)))

theorem projected_apply (R : Vec n →ₗ[ℝ] Vec n) (v : Vec n) :
    projected R *ᵥ v = (2:ℝ) • (centering n *ᵥ R (centering n *ᵥ v)) := by
  rw [projected,LinearMap.toMatrix'_mulVec]
  rfl

theorem lap_center (G : Graph n m) : G.lap * centering n = G.lap := by
  have t := congrArg Matrix.transpose G.lap_project
  rwa [transpose_mul,centering_symm,lap_symm] at t

structure HalfSolve (G : Graph n m) (Z : Matrix (Fin n) (Fin n) ℝ)
    (R : Vec n →ₗ[ℝ] Vec n) : Prop where
  symmetric : Zᵀ = Z
  kernel : ∀ v, Z *ᵥ v = 0 ↔ G.lap *ᵥ v = 0
  solve : ∀ v, Z *ᵥ R (G.lap *ᵥ v) = (1/2:ℝ) • (G.lap *ᵥ v)

theorem HalfSolve.inverse (h : HalfSolve G Z R) (conn : G.PositiveConnected) (hn : 0 < n) :
    IsMoorePenrose Z (projected R) := by
  let P := centering n
  let B := projected R
  have zp : Z * P = Z := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec,← sub_eq_zero,← mulVec_sub,h.kernel,mulVec_sub,mulVec_mulVec,lap_center,sub_self]
  have pz : P * Z = Z := by
    have t := congrArg Matrix.transpose zp
    rw [transpose_mul,h.symmetric,centering_symm] at t
    exact t
  have pb : P * B = B := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec,projected_apply,mulVec_smul,centering_fixed (centering_zero hn _)]
  have zb : Z * B = P := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec,projected_apply,mulVec_smul,mulVec_mulVec,zp]
    obtain ⟨x,sol,_⟩ := (conn.centered hn (centering_zero hn v)).exists
    rw [← sol,h.solve,smul_smul]
    norm_num
  have bz : B * Z = P := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec]
    apply (conn.centered hn (G.lap_sum_zero v)).unique
    · constructor
      · rw [← sub_eq_zero,← mulVec_sub,← h.kernel,mulVec_sub,mulVec_mulVec,zb,mulVec_mulVec,pz,sub_self]
      have e := centering_zero hn (B *ᵥ (Z *ᵥ v))
      rwa [mulVec_mulVec,pb] at e
    exact ⟨by rw [mulVec_mulVec,lap_center],centering_zero hn _⟩
  change IsMoorePenrose Z B
  exact ⟨by rw [zb,pz],by rw [bz,pb],by rw [zb,centering_symm],by rw [bz,centering_symm]⟩

def paperIteration (G : Graph n m) (B : Matrix (Fin n) (Fin n) ℝ) (b : Vec n) : ℕ → Vec n
  | 0 => 0
  | i+1 =>
    let x := paperIteration G B b i
    x - (1/2:ℝ) • (B *ᵥ (G.lap *ᵥ x - b))

theorem centered_iteration {b : Vec n} (hb : ∑ i, b i = 0) {v : ℕ → Vec n}
    (start : v 0 = 0) (step : ∀ i, v (i+1) = v i - R (G.lap *ᵥ v i - b)) (i : ℕ) :
    centering n *ᵥ v i = G.paperIteration (projected R) b i := by
  induction i with
  | zero => rw [start,mulVec_zero,paperIteration]
  | succ i ih =>
    rw [step,mulVec_sub,paperIteration,← ih]
    dsimp only
    rw [mulVec_mulVec,lap_center,projected_apply,
      mulVec_sub,centering_fixed (G.lap_sum_zero _),centering_fixed hb,smul_smul]
    norm_num

end
end GraphAlgorithms.Graph

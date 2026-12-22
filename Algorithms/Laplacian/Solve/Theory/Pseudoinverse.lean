import Algorithms.Laplacian.Solve.Theory.Connected
import Algorithms.Matrix.Core.Theory.Pseudoinverse

/-! Identify the zero-mean solution with application of the Moore–Penrose
inverse. The inverse itself is used only in the specification. -/
namespace GraphAlgorithms.Graph
open Matrix MatrixAlgorithms Finset
noncomputable section
variable {n m : ℕ} {G : Graph n m}

def centering (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of fun _ _ => (n:ℝ)⁻¹

theorem centering_apply (b : Vec n) :
    centering n *ᵥ b = b - fun _ => (n:ℝ)⁻¹ * ∑ j, b j := by
  rw [centering,sub_mulVec,one_mulVec]
  ext i
  simp [mulVec,dotProduct,Finset.mul_sum]

theorem centering_zero (hn : 0 < n) (b : Vec n) :
    ∑ i, (centering n *ᵥ b) i = 0 := by
  rw [centering_apply]
  simp only [Pi.sub_apply,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_mul,sub_self]

theorem centering_fixed {b : Vec n} (h : ∑ i, b i = 0) : centering n *ᵥ b = b := by
  rw [centering_apply,h,mul_zero]
  exact sub_zero _

theorem lap_project (G : Graph n m) : centering n * G.lap = G.lap := by
  apply Matrix.mulVec_injective
  funext b
  rw [← mulVec_mulVec,centering_fixed (G.lap_sum_zero b)]

theorem centering_symm (n : ℕ) : (centering n)ᵀ = centering n := by
  rw [centering,transpose_sub,transpose_one]; rfl

theorem PositiveConnected.inverse (h : G.PositiveConnected) (hn : 0 < n) :
    ∃ B, IsMoorePenrose G.lap B ∧ G.lap * B = centering n ∧ B * G.lap = centering n := by
  let P := centering n
  have col (j : Fin n) : ∑ i, P i j = 0 := by
    simpa [mulVec_single_one,P] using centering_zero hn (Pi.single j 1)
  choose f hf using fun j => (h.centered hn (col j)).exists
  let B := Matrix.of fun i j => f j i
  have ab : G.lap * B = P := by
    ext i j
    exact congrFun (hf j).1 i
  have pb : P * B = B := by
    ext i j
    exact congrFun (centering_fixed (hf j).2) i
  have ap : G.lap * P = G.lap := by
    have t := congrArg Matrix.transpose G.lap_project
    rwa [transpose_mul,centering_symm,lap_symm] at t
  have centered (b : Vec n) : ∑ i, (B *ᵥ b) i = 0 := by
    have e := centering_zero hn (B *ᵥ b)
    rw [mulVec_mulVec,pb] at e
    exact e
  have ba : B * G.lap = P := by
    apply Matrix.mulVec_injective
    funext x
    rw [← mulVec_mulVec]
    apply (h.centered hn (G.lap_sum_zero x)).unique
    · exact ⟨by rw [mulVec_mulVec,ab,mulVec_mulVec,lap_project],centered _⟩
    exact ⟨by rw [mulVec_mulVec,ap],centering_zero hn _⟩
  exact ⟨B,⟨by rw [ab,lap_project],by rw [ba,pb],by rw [ab,centering_symm],
    by rw [ba,centering_symm]⟩,ab,ba⟩

def pinv (h : G.PositiveConnected) (hn : 0 < n) := (h.inverse hn).choose

theorem pinv_spec (h : G.PositiveConnected) (hn : 0 < n) :
    IsMoorePenrose G.lap (pinv h hn) := (h.inverse hn).choose_spec.1

theorem pinv_solution (h : G.PositiveConnected) (hn : 0 < n) {b : Vec n} (sum : ∑ i, b i = 0) :
    G.lap *ᵥ (pinv h hn *ᵥ b) = b ∧ ∑ i, (pinv h hn *ᵥ b) i = 0 := by
  obtain ⟨inv,ab,ba⟩ := (h.inverse hn).choose_spec
  unfold pinv
  refine ⟨by rw [mulVec_mulVec,ab,centering_fixed sum],?_⟩
  have e := centering_zero hn ((h.inverse hn).choose *ᵥ b)
  have left := inv.bab
  rw [ba] at left
  rwa [mulVec_mulVec,left] at e

end
end GraphAlgorithms.Graph

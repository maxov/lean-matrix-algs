import Algorithms.Laplacian.Concentration.Theory.TraceStep

/-! The negative drift of a single corrected edge pays for its second
moment. All expectations are finite. Both signs use the same drift. -/
namespace GraphAlgorithms.Elim.MGF
open MatrixAlgorithms (Vec)
noncomputable section
open Matrix Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n : ℕ} {ι : Type} [Fintype ι] {s r : ℝ} {H A : Mat n}
  {μ : ι → ℝ} {Z : ι → Mat n}

theorem norm_nn (v : Vec n) : 0 ≤ v ⬝ᵥ v :=
  sum_nonneg fun _ _ => mul_self_nonneg _

def Band (c : ℝ) (A : Mat n) := ∀ v, 0 ≤ quad A v ∧ quad A v ≤ c * (v ⬝ᵥ v)

def meanMat (μ : ι → ℝ) (Z : ι → Mat n) := ∑ i, μ i • Z i

theorem mean_herm (μ : ι → ℝ) (h : ∀ i, (Z i).IsHermitian) : (meanMat μ Z).IsHermitian := by
  unfold IsHermitian meanMat
  rw [conjTranspose_sum]
  exact sum_congr rfl fun i _ => (sym_smul (h i) (μ i)).eq

theorem mean_action (μ : ι → ℝ) (Z : ι → Mat n) (v w : Vec n) :
    (∑ i, μ i * ((Z i *ᵥ v) ⬝ᵥ w)) = (meanMat μ Z *ᵥ v) ⬝ᵥ w := by
  simp only [meanMat,sum_mulVec,smul_mulVec,sum_dotProduct,smul_dotProduct,smul_eq_mul]

theorem mean_quad (μ : ι → ℝ) (Z : ι → Mat n) (v : Vec n) :
    (∑ i, μ i * quad (Z i) v) = quad (meanMat μ Z) v := by
  simp only [quad,meanMat,sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul]

theorem mean_band (nn : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (thin : ∀ i, Band r (Z i)) : Band r (meanMat μ Z) := by
  intro v
  rw [← mean_quad]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (nn i) (thin i v).1,?_⟩
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (thin i v).2 (nn i)).trans ?_
  rw [← sum_mul,total,one_mul]

def adjusted (s : ℝ) (A M : Mat n) := s • A - (s+1/4) • M

theorem adjusted_half (hs : 1 ≤ |s|) (large : 16*s^2 ≤ r)
    (h : A.IsHermitian) (thin : Band (1/r) A) (g : H.IsHermitian) (b : Band (1/r) H) :
    Half (adjusted s A H) := by
  apply half_of_quad ((sym_smul h s).sub (sym_smul g _))
  intro v
  have hr : 0 < r := by nlinarith only [hs,sq_abs s,large]
  have nn : 0 ≤ v ⬝ᵥ v := norm_nn v
  rw [quad_sub,quad_smul,quad_smul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (thin v).1,abs_of_nonneg (b v).1]
  refine (add_le_add (mul_le_mul_of_nonneg_left (thin v).2 (abs_nonneg s))
    (mul_le_mul_of_nonneg_left (b v).2 (abs_nonneg _))).trans ?_
  rw [← add_mul,← mul_assoc]
  have hle : (|s| + |s+1/4|) * (1/r) ≤ 1/2 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hr]
    have u := abs_add_le s (1/4)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at u
    nlinarith only [u,hs,large,sq_abs s]
  simpa only [one_div,inv_mul_eq_div] using mul_le_mul_of_nonneg_right hle nn

private theorem expansion (s : ℝ) (A M : Mat n) (v : Vec n) :
    let w := adjusted s A M *ᵥ v
    w ⬝ᵥ w = s^2 * ((A *ᵥ v) ⬝ᵥ A *ᵥ v) -
      (2*s*(s+1/4)) * ((A *ᵥ v) ⬝ᵥ M *ᵥ v) + (s+1/4)^2 * ((M *ᵥ v) ⬝ᵥ M *ᵥ v) := by
  simp only [adjusted,sub_mulVec,smul_mulVec,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,dotProduct_comm (M *ᵥ v) (A *ᵥ v)]
  ring

private theorem drift (nn : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (hs : 1 ≤ |s|) (large : 16*s^2 ≤ r) (h : ∀ i, (Z i).IsHermitian)
    (thin : ∀ i, Band (1/r) (Z i)) (v : Vec n) :
    ∑ i, μ i * (1 + quad (adjusted s (Z i) (meanMat μ Z)) v +
      4 * ((adjusted s (Z i) (meanMat μ Z) *ᵥ v) ⬝ᵥ adjusted s (Z i) (meanMat μ Z) *ᵥ v)) ≤ 1 := by
  let M := meanMat μ Z
  have hr : 0 < r := by nlinarith only [hs,sq_abs s,large]
  have var : 4*s^2 * (∑ i, μ i * ((Z i *ᵥ v) ⬝ᵥ Z i *ᵥ v)) ≤ quad M v / 4 := by
    have le := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (square_le (h i) (thin i) v) (nn i)
    simp_rw [mul_left_comm (μ _) (1/r)] at le
    rw [← mul_sum,mean_quad] at le
    refine (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ 4*s^2)).trans ?_
    rw [← mul_assoc]
    have small : 4*s^2 * (1/r) ≤ 1/4 := by
      rw [← mul_div_assoc,div_le_iff₀ hr]
      linarith
    simpa only [one_div,inv_mul_eq_div] using
      mul_le_mul_of_nonneg_right small ((mean_band nn total thin) v).1
  have neg : (1/16 - s^2) * ((M *ᵥ v) ⬝ᵥ M *ᵥ v) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith only [hs,sq_abs s,large]) (norm_nn _)
  simp only [expansion]
  simp only [adjusted,quad_sub,quad_smul,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  simp only [mul_left_comm (μ _) s,mul_left_comm (μ _) 4,
    mul_left_comm (μ _) (s^2),mul_left_comm (μ _) (2*s*s+2*s*(1/4)),← mul_sum,
    ← sum_mul,mean_quad,mean_action,total]
  dsimp [M] at var neg
  linarith only [var,neg]

theorem edge_mgf (nn : ∀ i, 0 ≤ μ i) (total : ∑ i, μ i = 1)
    (hs : 1 ≤ |s|) (large : 16*s^2 ≤ r) (h : ∀ i, (Z i).IsHermitian)
    (thin : ∀ i, Band (1/r) (Z i)) (base : H.IsHermitian) :
    ∑ i, μ i * phi (H + adjusted s (Z i) (meanMat μ Z)) ≤ phi H := by
  have step i := local_bound base
    ((sym_smul (h i) s).sub (sym_smul (mean_herm μ h) (s+1/4)))
    (adjusted_half hs large (h i) (thin i) (mean_herm μ h) (mean_band nn total thin))
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (nn i)).trans ?_
  simp only [mul_sum]
  rw [sum_comm,phi_eq base]
  refine sum_le_sum fun j _ => ?_
  simp_rw [mul_left_comm (μ _) (Real.exp _)]
  rw [← mul_sum]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (drift nn total hs large h thin _)

end
end GraphAlgorithms.Elim.MGF

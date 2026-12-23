import Applications.Discrepancy.Signing.Theory.State
import Applications.Discrepancy.Curvature.Theory.Scalar
import Applications.Discrepancy.Signing.Theory.Positive
import Mathlib.Tactic.Abel

/-!
# The matrix path for a quadratic trial

Fix a supporting affine bound for each cap at the base point. The change in
the available margin is bounded below by a quadratic matrix polynomial.
The free margin follows that polynomial exactly, even at a tie of the cap.
-/

namespace MatrixDiscrepancy
noncomputable section
open Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {ι δ : Type} [Fintype ι]

def trialW (U : ι → Matrix δ δ ℂ) (r h u : ι → ℝ) : Matrix δ δ ℂ :=
  ∑ i, (trialMass (r i) (h i) (u i) / 12) • U i

def trialV (X U : ι → Matrix δ δ ℂ) (r h u : ι → ℝ) (t : ℝ) : Matrix δ δ ℂ :=
  (∑ i, (h i • X i + u i • U i)) - t • trialW U r h u

def trialM (M : Matrix δ δ ℂ) (X U : ι → Matrix δ δ ℂ) (r h u : ι → ℝ)
    (t : ℝ) : Matrix δ δ ℂ :=
  M - t • (∑ i, (h i • X i + u i • U i)) + (t^2 / 2) • trialW U r h u

theorem trialM_zero (M : Matrix δ δ ℂ) (X U : ι → Matrix δ δ ℂ) (r h u : ι → ℝ) :
    trialM M X U r h u 0 = M := by simp [trialM]

theorem trialV_zero (X U : ι → Matrix δ δ ℂ) (r h u : ι → ℝ) :
    trialV X U r h u 0 = ∑ i, (h i • X i + u i • U i) := by simp [trialV]

theorem trialV_herm (X U : ι → Matrix δ δ ℂ) (r h u : ι → ℝ)
    (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian) :
    (trialV X U r h u 0).IsHermitian := by
  rw [trialV_zero]
  unfold IsHermitian
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, star_trivial, star_trivial,
    (hX i).eq, (hU i).eq]

theorem trialM_herm (M : Matrix δ δ ℂ) (X U : ι → Matrix δ δ ℂ) (r h u : ι → ℝ)
    (hM : M.IsHermitian) (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian)
    (t : ℝ) : (trialM M X U r h u t).IsHermitian := by
  have hW : (trialW U r h u).IsHermitian := by
    unfold IsHermitian trialW
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conjTranspose_smul, star_trivial, (hU i).eq]
  unfold IsHermitian trialM
  rw [← trialV_zero X U r h u, conjTranspose_add, conjTranspose_sub, conjTranspose_smul,
    conjTranspose_smul, star_trivial, star_trivial, hM.eq, hW.eq,
    (trialV_herm X U r h u hX hU).eq]

variable [Fintype δ] [DecidableEq δ]

theorem trialM_deriv (M : Matrix δ δ ℂ) (X U : ι → Matrix δ δ ℂ) (r h u : ι → ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (trialM M X U r h u) (-trialV X U r h u t) t := by
  refine Eventually.of_forall fun t => ?_
  have ht := hasDerivAt_id' t
  have ht2 : HasDerivAt (fun s : ℝ => s^2 / 2) t t := by
    convert (ht.fun_pow 2).div_const 2 using 1
    norm_num
  have h1 := (ht.smul_const (∑ i, (h i • X i + u i • U i))).const_sub M
  unfold trialV
  rw [neg_sub, sub_eq_add_neg (t • _), add_comm (t • _)]
  simpa only [one_smul] using!
    h1.fun_add (ht2.smul_const (trialW U r h u))

theorem trialV_deriv (X U : ι → Matrix δ δ ℂ) (r h u : ι → ℝ) :
    HasDerivAt (trialV X U r h u) (-trialW U r h u) 0 := by
  simpa only [trialV, one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const
    (trialW U r h u)).const_sub (∑ i, (h i • X i + u i • U i))

theorem trialM_pd (M : Matrix δ δ ℂ) (X U : ι → Matrix δ δ ℂ) (r h u : ι → ℝ)
    (hM : M.PosDef) (hX : ∀ i, (X i).IsHermitian) (hU : ∀ i, (U i).IsHermitian) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (trialM M X U r h u t).PosDef := by
  apply pd_eventually (trialM M X U r h u) _ (trialM_deriv M X U r h u).self_of_nhds.continuousAt
    (trialM_herm M X U r h u hM.isHermitian hX hU)
  rwa [trialM_zero]

variable {p : ℕ} {B : ι → Matrix δ δ ℂ}

theorem trialM_margin {A : ∀ i, SpectralCap (B i) p} {K : Matrix δ δ ℂ}
    {x r : ι → ℝ} {M : Matrix δ δ ℂ} (X U : ι → Matrix δ δ ℂ) (h u : ι → ℝ)
    (hf : Feas A K x r M)
    (haff : ∀ i (y s : ℝ), (A i).H y s ≤
      (A i).H (x i) (r i) + ((y - x i) • X i + (s - r i) • U i)) (t : ℝ) :
    trialM M X U r h u t +
      (∑ i, (A i).H (x i + t * h i) (trialScale (r i) (h i) (u i) t)) ≤ K := by
  have hstep (i : ι) : (A i).H (x i + t * h i) (trialScale (r i) (h i) (u i) t) ≤
      (A i).H (x i) (r i) + (t • (h i • X i + u i • U i) -
        (t^2 / 2) • (trialMass (r i) (h i) (u i) / 12) • U i) := by
    apply (haff i _ _).trans_eq
    have hs : trialScale (r i) (h i) (u i) t - r i =
        t * u i - (t^2 / 2) * (trialMass (r i) (h i) (u i) / 12) := by
      unfold trialScale
      ring
    rw [hs, add_sub_cancel_left, smul_add, smul_smul, smul_smul, smul_smul, sub_smul,
      add_sub_assoc]
  apply (add_le_add_right (Finset.sum_le_sum fun i _ => hstep i) _).trans
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  unfold trialM trialW
  apply le_trans _ hf.margin
  exact le_of_eq (by abel)

end
end MatrixDiscrepancy

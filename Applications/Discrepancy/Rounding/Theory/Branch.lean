import Applications.Discrepancy.Rounding.Theory.Program

/-! A normalized supporting direction and the opposite path. -/
namespace MatrixDiscrepancy.Algorithm
open Matrix StepCount
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {δ γ : Type} [Fintype δ] [DecidableEq δ] {goal : γ → Prop} {p b : ℕ}
local instance instCStarAlgebraMatrixComplex_discrepancy : CStarAlgebra (Matrix δ δ ℂ) where

theorem slope_norms {r : ℝ} (hp : 2 ≤ p) (hr : 8 < r) {X U : Matrix δ δ ℂ}
    (hX : X.IsHermitian) (heq : (p:ℝ) • X ^ 2 ≤ U)
    (hb : U ≤ (4 / ((p:ℝ) * r ^ 2)) • (1 : Matrix δ δ ℂ)) :
    ‖X‖ ≤ 1 ∧ ‖U‖ ≤ 1 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hpos : 0 ≤ X^2 := by
    simpa only [pow_two, hX.eq] using (posSemidef_conjTranspose_mul_self X).nonneg
  have hp2 : 4 / ((p:ℝ) * r ^ 2) ≤ 1 := by
    have h2 : (2:ℝ) * 64 ≤ (p:ℝ) * r^2 :=
      mul_le_mul hp' (by nlinarith) (by norm_num) (by linarith)
    apply (div_le_iff₀ (by linarith : 0 < (p:ℝ)*r^2)).mpr
    linarith
  have hu : U ≤ (1:ℝ) • (1 : Matrix δ δ ℂ) :=
    hb.trans (smul_le_smul_of_nonneg_right hp2 zero_le_one)
  have hl : X^2 ≤ U := by
    simpa only [one_smul] using
      (smul_le_smul_of_nonneg_right (by linarith : (1:ℝ) ≤ p) hpos).trans heq
  have ht := (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one hpos).mpr
    (by rw [Algebra.algebraMap_eq_smul_one]; exact hl.trans hu)
  have hsq : ‖X^2‖ = ‖X‖ * ‖X‖ := by
    simpa only [pow_two, star_eq_conjTranspose, hX.eq] using
      (CStarRing.norm_star_mul_self (x := X))
  rw [hsq] at ht
  refine ⟨by nlinarith, (CStarAlgebra.norm_le_iff_le_algebraMap _ zero_le_one
    (hpos.trans hl)).mpr ?_⟩
  rw [Algebra.algebraMap_eq_smul_one]
  exact hu

namespace State
variable (a : State δ goal p b)
structure Branch where
  X : a.I → Matrix δ δ ℂ
  U : a.I → Matrix δ δ ℂ
  h : a.I → ℝ
  u : a.I → ℝ
  hX : ∀ i, (X i).IsHermitian
  hU : ∀ i, (U i).IsHermitian
  xnorm : ∀ i, ‖X i‖ ≤ 1
  unorm : ∀ i, ‖U i‖ ≤ 1
  vel : ∀ i, |h i| ≤ 1 ∧ |u i| ≤ 1
  aff : ∀ i (y s : ℝ), (a.A i).H y s ≤ (a.A i).H (a.x i) (a.r i) +
    ((y - a.x i) • X i + (s - a.r i) • U i)
  bend : deriv (deriv (trialValue a.A a.M X U a.x a.r h u)) 0 ≤ -1 / (48 * (b:ℝ))

theorem branch_exists (q : Budget δ p b) (hv : a.pot ≤ b) (hd : a.done = false) :
    Nonempty a.Branch := by
  have hc : Fintype.card a.I ≠ 0 := of_decide_eq_false hd
  have : Nonempty a.I := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hc)
  obtain ⟨X,U,h,u,hX,hU,hv',_,he,hb,ha,_,hc⟩ :=
    normalized_trial q.order a.feas (by linarith [q.lb] : (1:ℝ) ≤ b) hv
  have hnu (i : a.I) := slope_norms q.order (a.feas.eight i) (hX i) (he i) (hb i)
  exact ⟨X,U,h,u,hX,hU,fun i => (hnu i).1, fun i => (hnu i).2,hv',ha,hc⟩

theorem reverse_path (X U : a.I → Matrix δ δ ℂ) (h u : a.I → ℝ) :
    trialValue a.A a.M X U a.x a.r (-h) (-u) =
      fun t => trialValue a.A a.M X U a.x a.r h u (-t) := by
  funext t
  simp only [trialValue, trialM, trialScale, trialMass, trialW, Pi.neg_apply,
    neg_sq, neg_mul, mul_neg, neg_smul, ← neg_add, Finset.sum_neg_distrib, smul_neg]
end State
end
end MatrixDiscrepancy.Algorithm

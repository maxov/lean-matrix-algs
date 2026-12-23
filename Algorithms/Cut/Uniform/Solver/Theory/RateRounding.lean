import Algorithms.Cut.Uniform.Solver.Theory.Perturbation
import Algorithms.Foundations.Approximation.Root

/-! The next diagonal can use dyadic square roots of the checked
answer. Its square serves as the energy-accurate solution in the
occupation proof. Four times the solve precision suffices. -/
noncomputable section
namespace UniformCut.SDD
open Spectral CutCertificate RAMLib.Approximation

def rootSteps (p : ℕ) := p*4+1
def roundedRoot (p : ℕ) (y : ℝ) := Root.lower y (rootSteps p)

theorem root_identity (p : ℕ) (y : ℝ) :
    roundedRoot p y = Real.sqrt ((roundedRoot p y)^2) :=
  (Real.sqrt_sq (Root.nonneg ..)).symm

private theorem root_budget {U q ε : ℝ} {k : ℕ}
    (up : 0 < U) (pos : 0 < q) (top : q ≤ 1) (hk : 0 < k) (lo : 0 ≤ ε)
    (hi : ε ≤ q/(2*k) / ((1+(1:ℝ)⁻¹)*(1+U)*(1+1))) :
    U * (ε^4)^2 ≤ ε^2 * (q*q)^2 := by
  have ks : (1:ℝ) ≤ k := by exact_mod_cast hk
  have bound : ε*(1+U) ≤ q := by
    have ub := (le_div_iff₀ (by positivity)).mp hi
    have lt : q/(2*k) ≤ q := (div_le_self pos.le (by linarith))
    rw [inv_one] at ub
    nlinarith only [ub,lt,mul_nonneg lo (by linarith : 0 ≤ 1+U)]
  have small : ε ≤ q := by nlinarith
  have upper : U*ε^2 ≤ 1 := by
    have h : U*ε ≤ 1 := by linarith
    exact (show U*ε^2 = U*ε*ε by ring).le.trans
      ((mul_le_mul h (small.trans top) lo zero_le_one).trans_eq (one_mul _))
  calc
    _ = U*ε^2 * (ε^2 * ε^4) := by ring
    _ ≤ 1 * (ε^2 * q^4) := mul_le_mul upper
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo small _) (sq_nonneg _))
      (by positivity) zero_le_one
    _ = _ := by ring

variable {V E : Type} [DecidableEq V] {vs : List V} {es : List E} {src dst : E → V}
  {d α y : V → ℝ} {w : E → ℝ} {q W : ℝ} {k r p : ℕ}

theorem rate_rounded (g : Graph vs es src dst) (hr : r < k)
    (hq : 0 < q) (q1 : q ≤ 1) (floor : ∀ i, 2*q ≤ α i) (unit : total vs α = 1)
    (prev : ∀ i, q ≤ d i ∧ d i ≤ 1) (wn : 0 ≤ W) (hw : ∀ e, 0 ≤ w e ∧ w e ≤ W)
    (solver : Approx vs es src dst (fun i => (d i)⁻¹) w (target k r α) y ((2:ℝ)^p)⁻¹)
    (hi : ((2:ℝ)^p)⁻¹ ≤ tolerance es 1 q⁻¹ W 1 (q / (2*k))) :
    Approx vs es src dst (fun i => (d i)⁻¹) w (target k r α)
      (fun i => (roundedRoot p (y i))^2) (2 * ((2:ℝ)^p)⁻¹) := by
  have b : Bounds (fun i => (d i)⁻¹) w 1 q⁻¹ W := by
    refine ⟨one_pos,by positivity,wn,?_,hw⟩
    intro i
    have dp := hq.trans_le (prev i).1
    exact ⟨(one_le_inv₀ dp).mpr (prev i).2,inv_anti₀ hq (prev i).1⟩
  have box := rate_box g hr hq floor unit prev wn hw solver (by positivity) hi
  refine solver.perturb g b (a := q*q) (δ := (((2:ℝ)^p)⁻¹)^4) ?_ (by positivity) ?_
    (root_budget (b.up es) hq q1 (Nat.zero_lt_of_lt hr) (by positivity) hi)
  · intro x eq
    have exactSol : Approx vs es src dst (fun i => (d i)⁻¹) w (target k r α) x 0 := by
      refine ⟨x,eq,?_⟩
      simp [energy,form,total_zero]
    exact (rate_box g hr hq floor unit prev wn hw exactSol le_rfl
      (le_trans (by positivity) hi)).1
  intro i
  rw [inv_pow,← pow_mul]
  exact Root.square_error ((mul_nonneg hq.le hq.le).trans (box.1 i)) (box.2 i) (p*4)

end UniformCut.SDD

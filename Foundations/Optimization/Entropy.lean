module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Relative entropy on finite vectors. Comparison points may have zero
coordinates. Positive multiplicative updates preserve simplex interiors. -/
@[expose] public section
noncomputable section
namespace RAMLib.Entropy
open Finset Real
variable {I : Type} [Fintype I]

def Simplex (p : I → ℝ) := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def Interior (p : I → ℝ) := (∀ i, 0 < p i) ∧ ∑ i, p i = 1

theorem Interior.simplex {p : I → ℝ} (hp : Interior p) : Simplex p :=
  ⟨fun i => (hp.1 i).le,hp.2⟩

def rel (q p : ℝ) := p * (log p - log q) - p + q

theorem hellinger_le {p q : ℝ} (hq : 0 < q) (hp : 0 ≤ p) :
    (√p - √q)^2 ≤ rel q p := by
  rcases hp.eq_or_lt with h|h
  · rw [← h]
    simp [rel,sq_sqrt hq.le]
  have l := log_le_sub_one_of_pos (div_pos (sqrt_pos.2 hq) (sqrt_pos.2 h))
  rw [log_div (sqrt_pos.2 hq).ne' (sqrt_pos.2 h).ne',log_sqrt hq.le,log_sqrt hp] at l
  have mul := mul_le_mul_of_nonneg_left l hp
  have eq : p * (√q / √p) = √p * √q := by
    field_simp
    exact (sq_sqrt hp).symm
  rw [mul_sub p (√q / √p),eq] at mul
  unfold rel
  linarith [sq_sqrt hp,sq_sqrt hq.le]

/-- Bregman divergence of negative entropy based at `q`. -/
def kl (q p : I → ℝ) := ∑ i, rel (q i) (p i)

variable {p q w : I → ℝ}

theorem kl_nonneg (hq : Interior q) (hp : Simplex p) : 0 ≤ kl q p :=
  sum_nonneg fun i _ => (sq_nonneg _).trans (hellinger_le (hq.1 i) (hp.1 i))

def logs (p : I → ℝ) (i : I) := log (p i)

theorem three (q p u : I → ℝ) :
    (logs p - logs q) ⬝ᵥ (u-p) = kl q u - kl p u - kl q p := by
  simp only [dotProduct,Pi.sub_apply,logs,kl,rel,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

def mass (q w : I → ℝ) := ∑ i, q i * w i

def tilt (q w : I → ℝ) (i : I) := q i * w i / mass q w

theorem mass_pos (hq : Simplex q) (hw : ∀ i, 0 < w i) : 0 < mass q w := by
  have ⟨i,_,hi⟩ : ∃ i ∈ univ, 0 < q i := by
    by_contra! neg
    have := sum_nonpos neg
    linarith [hq.2]
  exact sum_pos' (fun j _ => mul_nonneg (hq.1 j) (hw j).le)
    ⟨i,mem_univ _,mul_pos hi (hw i)⟩

theorem Interior.tilt (hq : Interior q) (hw : ∀ i, 0 < w i) : Interior (tilt q w) := by
  have hm := mass_pos hq.simplex hw
  refine ⟨fun i => div_pos (mul_pos (hq.1 i) (hw i)) hm,?_⟩
  simp only [Entropy.tilt,← sum_div]
  exact div_self hm.ne'

/-- Normalizing after a positive reweighting retains the choice of base distribution. -/
theorem tilt_ne (hp : Simplex p) (hq : Simplex q) (hw : ∀ i, 0 < w i)
    (diff : p ≠ q) : tilt p w ≠ tilt q w := by
  intro eq
  have e (i) : p i * mass q w = q i * mass p w := by
    have a := (div_eq_div_iff (mass_pos hp hw).ne' (mass_pos hq hw).ne').mp (congrFun eq i)
    apply mul_right_cancel₀ (hw i).ne'
    linarith
  have g := sum_congr (s₁ := univ) rfl (fun i _ => e i)
  rw [← sum_mul,← sum_mul,hp.2,hq.2,one_mul,one_mul] at g
  apply diff
  funext i
  apply mul_right_cancel₀ (mass_pos hq hw).ne'
  rw [e,g]

/-- The constant from normalization cancels against differences in the simplex. -/
theorem tilt_logs (hq : Interior q) (hw : ∀ i, 0 < w i) {u v : I → ℝ}
    (hu : Simplex u) (hv : Simplex v) :
    (logs (tilt q w) - logs q) ⬝ᵥ (u-v) = logs w ⬝ᵥ (u-v) := by
  have c : (∑ i, log (mass q w) * (u i - v i)) = 0 := by
    rw [← mul_sum,sum_sub_distrib,hu.2,hv.2,sub_self,mul_zero]
  rw [← sub_zero (logs w ⬝ᵥ (u-v)),← c]
  simp only [dotProduct,Pi.sub_apply,logs,tilt,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [log_div (mul_pos (hq.1 i) (hw i)).ne' (mass_pos hq.simplex hw).ne',
      log_mul (hq.1 i).ne' (hw i).ne']
  ring

end RAMLib.Entropy

module

public import Foundations.Optimization.Entropy

/-! Scalar estimates for the box-simplex regularizer. Comparing square roots
of the simplex masses gives a relative Lipschitz bound directly, with no
lower bound on a positive mass. -/
@[expose] public section
noncomputable section
namespace RAMLib.BoxSimplex
open Real Entropy

private theorem young {p q u v k : ℝ} (hq : 0 < q) (hp : 0 ≤ p)
    (hu : |u| ≤ k) (hv : |v| ≤ 2) :
    |p-q| * |u| * |v| ≤ p*v^2/2 + (2*k^2+2*k) * rel q p ∧
    |p-q| * |u| * |v| ≤ q*v^2/2 + (2*k^2+2*k) * rel q p := by
  have hk := (abs_nonneg _).trans hu
  let a := √p
  let b := √q
  let h := |a-b|
  have hn : 0 ≤ h := abs_nonneg _
  have ap : 0 ≤ a := sqrt_nonneg _
  have bp : 0 ≤ b := sqrt_nonneg _
  have ae : a^2 = p := sq_sqrt hp
  have be : b^2 = q := sq_sqrt hq.le
  have he : h^2 ≤ rel q p := by rw [show h^2 = (√p-√q)^2 from sq_abs _]; exact hellinger_le hq hp
  have de : |p-q| = h * (a+b) := by
    rw [show p-q = (a-b)*(a+b) by linarith,abs_mul,abs_of_nonneg (add_nonneg ap bp)]
  have bound (z : ℝ) (sum : a+b ≤ 2*z+h) :
      |p-q| * |u| * |v| ≤ z^2*v^2/2 + (2*k^2+2*k) * rel q p := by
    calc
      _ ≤ h * (2*z+h)*k*|v| := by
        rw [de]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left sum hn) hu (abs_nonneg _)
            (mul_nonneg hn (le_trans (add_nonneg ap bp) sum))) (abs_nonneg _)
      _ ≤ z^2*|v|^2/2 + (2*k^2+2*k)*h^2 := by
        linarith [sq_nonneg (z*|v| - 2*k*h),mul_le_mul_of_nonneg_left hv
          (mul_nonneg (sq_nonneg h) hk)]
      _ ≤ _ := by
        rw [sq_abs]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by positivity))
  constructor
  · convert bound a (by unfold h; linarith [neg_le_abs (a-b)]) using 1
    rw [ae]
  · convert bound b (by unfold h; linarith [le_abs_self (a-b)]) using 1
    rw [be]

def mixed (x q u p : ℝ) := p*(u-x)^2 + 2*x*(u-x)*(p-q)

theorem mixed_lower {x q u p : ℝ} (hx : |x| ≤ 1) (hu : |u| ≤ 1)
    (hq : 0 < q) (hp : 0 ≤ p) :
    p*(u-x)^2/2 ≤ mixed x q u p + 12*rel q p ∧
    q*(u-x)^2/2 ≤ mixed x q u p + 12*rel q p := by
  have d := (abs_sub _ _).trans (show |u|+|x| ≤ 2 by linarith)
  have low (a : ℝ) : -(p-q)*a*(u-x) ≤ |p-q| * |a| * |u-x| := by
    simpa only [abs_mul,abs_neg] using le_abs_self (-(p-q)*a*(u-x))
  unfold mixed
  constructor
  · have h := young hq hp (show |2*x| ≤ 2 by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith) d
    linarith [h.1,low (2*x)]
  · have h := young hq hp ((abs_add_le u x).trans (show |u|+|x| ≤ 2 by linarith)) d
    linarith [h.2,low (u+x)]

theorem mixed_change {x q u p v r : ℝ} (hx : |x| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hq : 0 < q) (hp : 0 < p) (hr : 0 ≤ r) :
    |(p-q)*(u-v) - (u-x)*(p-r)| ≤
      mixed x q u p + mixed u p v r + 16*(rel q p + rel p r) := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_sub_comm u v,abs_sub_comm p r]
  have a := (young hq hp.le (show |(1:ℝ)| ≤ 1 by norm_num)
    ((abs_sub v u).trans (show |v|+|u| ≤ 2 by linarith))).1
  have b := (young hp hr (show |(1:ℝ)| ≤ 1 by norm_num)
    ((abs_sub u x).trans (show |u|+|x| ≤ 2 by linarith))).2
  rw [abs_one] at a b
  linarith [(mixed_lower hx hu hq hp.le).1,(mixed_lower hu hv hp hr).2]

end RAMLib.BoxSimplex

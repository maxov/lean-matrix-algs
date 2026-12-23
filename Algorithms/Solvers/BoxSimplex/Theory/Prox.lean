module

public import Foundations.Optimization.BoxSimplex.Game

/-! Box and entropy steps for the accelerated box-simplex solver. The
formulas use arithmetic and a positive approximation to the exponential.
Logarithms appear only in the error analysis. -/
@[expose] public section
noncomputable section
namespace RAMLib.BoxSimplex
open Entropy Finset

/-- Minimize `v*x + w*x^2` on [-1, 1] for nonnegative w.
The two face checks also handle zero weight. -/
def minimize (v w : ℝ) := if 2*w ≤ -v then 1 else if 2*w ≤ v then -1 else -v / (2*w)

theorem minimize_spec {v w x : ℝ} (hx : |x| ≤ 1) :
    |minimize v w| ≤ 1 ∧ (v + 2 * minimize v w * w) * (minimize v w - x) ≤ 0 := by
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  unfold minimize
  split
  · exact ⟨by norm_num,mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)⟩
  split
  · exact ⟨by norm_num,mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)⟩
  have pos : 0 < 2*w := by linarith
  constructor
  · rw [abs_le]
    exact ⟨(le_div_iff₀ pos).mpr (by linarith),(div_le_iff₀ pos).mpr (by linarith)⟩
  have wp : 0 < w := by linarith
  have eq : v + 2 * (-v / (2*w)) * w = 0 := by field_simp; ring
  rw [eq,zero_mul]

variable {X Y : Type} [Fintype X] [Fintype Y]
variable (A : X → Y → ℝ) (g z : Point X Y)

def respond (y : Y → ℝ) : Point X Y :=
  ⟨fun i => minimize (g.x i - rx A z i) (weight A y i), y⟩

theorem respond_spec {y : Y → ℝ} (hy : Interior y) :
    Valid (respond A g z y) ∧ Best A (g.x - rx A z) (respond A g z y) := by
  refine ⟨⟨fun i => (minimize_spec (v := g.x i - rx A z i) (w := weight A y i)
    (show |(0:ℝ)| ≤ 1 by norm_num)).1,hy⟩,?_⟩
  intro x hx
  exact sum_nonpos fun i _ => (minimize_spec (w := weight A y i) (hx i)).2

/-- Exponential accuracy required at the column-specific arguments. -/
def Accurate (E : ℝ → ℝ) (δ : ℝ) (g : Point X Y) :=
  ∀ j r, |r| ≤ (|g.y j| + 1)/16 → 0 < E r ∧ |Real.log (E r) - r| ≤ δ

variable (E : ℝ → ℝ) (a : ℝ) (p : Point X Y)

def arg (j : Y) := -(g.y j + energy A p.x j - energy A z.x j) / a

def factors (j : Y) := z.y j / p.y j * E (arg A g z a p j)

/-- An entropic step from the independently chosen base `t`. -/
def update (t : Y → ℝ) := tilt t (factors A g z E a p)

variable {A g z E a p} {δ : ℝ} {t : Y → ℝ}

omit [Fintype Y] in
private theorem energy_range (norm : Columns A) (hz : Box z.x) (j : Y) :
    0 ≤ energy A z.x j ∧ energy A z.x j ≤ 1 := by
  refine ⟨sum_nonneg (fun i _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)),?_⟩
  apply le_trans _ (norm j)
  apply sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (abs_nonneg _)
    (by nlinarith [sq_abs (z.x i),hz i,abs_nonneg (z.x i)])

private theorem arg_bound (norm : Columns A) (ha : 16 ≤ a)
    (hz : Valid z) (hp : Valid p) (g : Point X Y) (j : Y) :
    |arg A g z a p j| ≤ (|g.y j|+1)/16 := by
  obtain ⟨z0,z1⟩ := energy_range norm hz.1 j
  obtain ⟨p0,p1⟩ := energy_range norm hp.1 j
  have pos : 0 < a := by linarith
  rw [arg,abs_div,abs_of_pos pos,abs_neg]
  apply div_le_div₀ (by positivity) _ (by norm_num) ha
  rw [abs_le]
  constructor <;> linarith [le_abs_self (g.y j),neg_le_abs (g.y j)]

theorem factors_pos (norm : Columns A) (ha : 16 ≤ a) (hz : Valid z) (hp : Valid p)
    (acc : Accurate E δ g) (j : Y) : 0 < factors A g z E a p j :=
  mul_pos (div_pos (hz.2.1 j) (hp.2.1 j)) (acc _ _ (arg_bound norm ha hz hp g j)).1

theorem update_spec (norm : Columns A) (ha : 16 ≤ a) (hz : Valid z) (hp : Valid p)
    (ht : Interior t) (acc : Accurate E δ g) :
    let w := update A g z E a p t
    Interior w ∧ ∀ u, Simplex u →
      (g.y + ry A a p - ry A a z) ⬝ᵥ (w-u) ≤
        a*(kl t u - kl w u - kl t w) + 2*a*δ := by
  intro w
  let f := factors A g z E a p
  have hf := factors_pos norm ha hz hp acc
  have hw : Interior w := ht.tilt hf
  refine ⟨hw,fun u hu => ?_⟩
  let v := g.y + ry A a p - ry A a z
  have pos : 0 < a := by linarith
  have err (j) : |v j + a * logs f j| ≤ a*δ := by
    have eq : v j + a * logs f j = a * (Real.log (E (arg A g z a p j)) - arg A g z a p j) := by
      simp only [v,ry,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,logs,f,factors]
      rw [Real.log_mul (div_pos (hz.2.1 j) (hp.2.1 j)).ne'
          (acc _ _ (arg_bound norm ha hz hp g j)).1.ne',
        Real.log_div (hz.2.1 j).ne' (hp.2.1 j).ne']
      unfold arg
      field_simp
      ring
    rw [eq,abs_mul,abs_of_pos pos]
    exact mul_le_mul_of_nonneg_left (acc _ _ (arg_bound norm ha hz hp g j)).2 pos.le
  have bd : (v + a • logs f) ⬝ᵥ (w-u) ≤ ∑ j, a*δ*(w j + u j) := by
    apply sum_le_sum
    intro j _
    have e := abs_le.mp (err j)
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right e.2 (hw.1 j).le,
      mul_le_mul_of_nonneg_right e.1 (hu.1 j)]
  rw [← mul_sum,sum_add_distrib,show (∑ j, w j) = 1 from hw.2,hu.2,
    add_dotProduct,smul_dotProduct,smul_eq_mul] at bd
  have logs_eq : (logs w - logs t) ⬝ᵥ (u-w) = logs f ⬝ᵥ (u-w) := tilt_logs ht hf hu hw.simplex
  rw [← Entropy.three,logs_eq]
  change v ⬝ᵥ (w-u) ≤ a*(logs f ⬝ᵥ (u-w)) + _
  simp only [dotProduct_sub] at bd ⊢
  linarith

end RAMLib.BoxSimplex

module

public import Foundations.Optimization.BoxSimplex.Scalar

/-! Joint convexity and a three-point identity for the coupled regularizer
`∑ᵢⱼ |Aᵢⱼ| xᵢ² yⱼ + α ∑ⱼ yⱼ log yⱼ`. Only the base distribution needs positive
coordinates. -/
@[expose] public section
noncomputable section
namespace RAMLib.BoxSimplex
open Entropy Finset

structure Point (X Y : Type) where
  x : X → ℝ
  y : Y → ℝ

variable {X Y : Type} [Fintype X] [Fintype Y]

def Box (x : X → ℝ) := ∀ i, |x i| ≤ 1

def Feasible (z : Point X Y) := Box z.x ∧ Simplex z.y

def Valid (z : Point X Y) := Box z.x ∧ Interior z.y

omit [Fintype X] in
theorem Valid.feasible {z : Point X Y} (hz : Valid z) : Feasible z :=
  ⟨hz.1,hz.2.simplex⟩

variable (A : X → Y → ℝ)

def Columns := ∀ j, ∑ i, |A i j| ≤ 1

def weight (y : Y → ℝ) (i : X) := ∑ j, |A i j| * y j

def energy (x : X → ℝ) (j : Y) := ∑ i, |A i j| * x i ^ 2

def rx (z : Point X Y) (i : X) := 2 * z.x i * weight A z.y i

/-- Entropy derivative up to an additive constant on the simplex. -/
def ry (a : ℝ) (z : Point X Y) := energy A z.x + a • logs z.y

def divergence (a : ℝ) (z u : Point X Y) :=
  (∑ j, ∑ i, |A i j| * mixed (z.x i) (z.y j) (u.x i) (u.y j)) + a * kl z.y u.y

theorem same_x (a : ℝ) (z : Point X Y) (w : Y → ℝ) :
    divergence A a z ⟨z.x,w⟩ = a * kl z.y w := by simp [divergence,mixed]

theorem three (a : ℝ) (z p u : Point X Y) :
    (rx A p - rx A z) ⬝ᵥ (u.x-p.x) + (ry A a p - ry A a z) ⬝ᵥ (u.y-p.y) =
      divergence A a z u - divergence A a p u - divergence A a z p := by
  rw [ry,ry,add_sub_add_comm,add_dotProduct,← smul_sub,smul_dotProduct,
      smul_eq_mul,Entropy.three]
  have eq :
      (rx A p - rx A z) ⬝ᵥ (u.x-p.x) + (energy A p.x - energy A z.x) ⬝ᵥ (u.y-p.y) =
      ∑ j, ∑ i, |A i j| * (mixed (z.x i) (z.y j) (u.x i) (u.y j) -
        mixed (p.x i) (p.y j) (u.x i) (u.y j) - mixed (z.x i) (z.y j) (p.x i) (p.y j)) := by
    simp only [dotProduct,Pi.sub_apply,rx,weight,energy,mul_sum,← sum_sub_distrib,sum_mul]
    rw [sum_comm (s := (univ : Finset X)),← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold mixed
    ring
  rw [← add_assoc,eq]
  simp only [divergence,mul_sub,sum_sub_distrib]
  ring

variable {A} {a : ℝ} {z u : Point X Y}

theorem Columns.nonneg (norm : Columns A) (ha : 16 ≤ a)
    (hz : Valid z) (hu : Feasible u) : 0 ≤ divergence A a z u := by
  unfold divergence kl
  rw [mul_sum,← sum_add_distrib]
  apply sum_nonneg
  intro j _
  have uj := hu.2.1 j
  have r := (sq_nonneg _).trans (hellinger_le (hz.2.1 j) (hu.2.1 j))
  have h :
      0 ≤ ∑ i, |A i j| * (mixed (z.x i) (z.y j) (u.x i) (u.y j) + 12*rel (z.y j) (u.y j)) :=
    sum_nonneg fun i _ => mul_nonneg (abs_nonneg _)
      ((by positivity : 0 ≤ u.y j * (u.x i - z.x i)^2 / 2).trans
        (mixed_lower (hz.1 i) (hu.1 i) (hz.2.1 j) (hu.2.1 j)).1)
  simp only [mul_add,sum_add_distrib,← sum_mul] at h
  exact h.trans (add_le_add le_rfl (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [norm j]) r))


/-- Optimality in the box with a fixed linear term. -/
def Best (A : X → Y → ℝ) (v : X → ℝ) (z : Point X Y) :=
  ∀ x, Box x → (v + rx A z) ⬝ᵥ (z.x-x) ≤ 0

/-- Relative smoothness after minimizing over the box. The two best
responses can lie on different faces or be nonunique. -/
theorem Columns.smooth (norm : Columns A) (ha : 16 ≤ a)
    {p : Point X Y} {v : X → ℝ} {w : Y → ℝ}
    (hz : Valid z) (hp : Valid p) (hw : Simplex w)
    (bz : Best A v z) (bp : Best A v p) :
    (ry A a p - ry A a z) ⬝ᵥ (p.y-w) ≤ a * kl z.y p.y + a * kl p.y w := by
  have zopt := bz p.x hp.1
  have popt := bp z.x hz.1
  have c := three A a z p ⟨z.x,p.y⟩
  rw [same_x A a z] at c
  have d := three A a z p ⟨p.x,w⟩
  rw [same_x A a p] at d
  have h := norm.nonneg ha hp (show Feasible ⟨z.x,p.y⟩ from ⟨hz.1,hp.2.simplex⟩)
  have k := norm.nonneg ha hz (show Feasible ⟨p.x,w⟩ from ⟨hp.1,hw⟩)
  simp only [dotProduct_sub,sub_dotProduct,add_dotProduct] at zopt popt c d ⊢
  linarith

end RAMLib.BoxSimplex

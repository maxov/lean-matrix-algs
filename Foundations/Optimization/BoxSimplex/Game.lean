module

public import Foundations.Optimization.BoxSimplex.Geometry

/-! In a box-simplex game the box player minimizes and the simplex player
maximizes. A single bound on the column norms suffices for relative
Lipschitzness of the saddle operator. -/
@[expose] public section
noncomputable section
namespace RAMLib.BoxSimplex
open Entropy Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

def cost (g z u : Point X Y) := g.x ⬝ᵥ (z.x-u.x) + g.y ⬝ᵥ (z.y-u.y)

variable (A : X → Y → ℝ) (b : Y → ℝ) (c : X → ℝ)

/-- Column values of the bilinear game, including a linear bias. -/
def score (x : X → ℝ) (j : Y) := b j + ∑ i, x i * A i j

def payoff (x : X → ℝ) (y : Y → ℝ) := c ⬝ᵥ x + y ⬝ᵥ score A b x

def Saddle (p : Point X Y) (ε : ℝ) := Feasible p ∧
  ∀ u, Feasible u → payoff A b c p.x u.y ≤ payoff A b c u.x p.y + ε

def gradient (p : Point X Y) : Point X Y :=
  ⟨fun i => c i + ∑ j, A i j * p.y j, -score A b p.x⟩

theorem gap (p u : Point X Y) :
    cost (gradient A b c p) p u = payoff A b c p.x u.y - payoff A b c u.x p.y := by
  have eq (x : X → ℝ) : (gradient A b c p).x ⬝ᵥ x =
      c ⬝ᵥ x + p.y ⬝ᵥ score A b x - p.y ⬝ᵥ b := by
    simp only [gradient,score,dotProduct,add_mul,sum_mul,mul_add,sum_add_distrib,mul_sum]
    rw [Finset.sum_comm (s := (univ : Finset X)) (t := (univ : Finset Y))]
    rw [add_comm (∑ j, p.y j*b j),← add_assoc,add_sub_cancel_right]
    congr 1
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    ring
  rw [cost,dotProduct_sub,eq,eq]
  simp only [payoff,gradient,neg_dotProduct,dotProduct_sub,dotProduct_comm (score A b p.x)]
  ring

variable {A}

/-- Relative Lipschitz bound for an absolute column sum at most one. -/
theorem Columns.relative (norm : Columns A) {z p u : Point X Y}
    (hz : Valid z) (hp : Valid p) (hu : Feasible u) :
    cost (gradient A b c p) p u - cost (gradient A b c z) p u ≤
      divergence A 16 z p + divergence A 16 p u := by
  have eq :
      cost (gradient A b c p) p u - cost (gradient A b c z) p u =
      ∑ j, ∑ i, A i j * ((p.y j - z.y j)*(p.x i - u.x i) -
          (p.x i - z.x i)*(p.y j - u.y j)) := by
    rw [cost,cost,add_sub_add_comm,← sub_dotProduct,← sub_dotProduct]
    simp only [gradient,score,dotProduct,Pi.sub_apply,Pi.neg_apply,neg_sub_neg,
      add_sub_add_left_eq_sub,← sum_sub_distrib,sum_mul]
    rw [sum_comm (s := (univ : Finset X)),← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [eq,divergence,divergence,add_add_add_comm,← mul_add]
  simp only [kl,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro j _
  let r := rel (z.y j) (p.y j) + rel (p.y j) (u.y j)
  have rn : 0 ≤ r := add_nonneg
    ((sq_nonneg _).trans (hellinger_le (hz.2.1 j) (hp.2.1 j).le))
    ((sq_nonneg _).trans (hellinger_le (hp.2.1 j) (hu.2.1 j)))
  have e : ∑ i, |A i j| * (16 * r) ≤ 16 * r := by
    rw [← sum_mul]
    exact mul_le_of_le_one_left (by positivity) (norm j)
  apply le_trans _ (add_le_add le_rfl e)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply (le_abs_self _).trans
  rw [abs_mul,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left
    (mixed_change (hz.1 i) (hp.1 i) (hu.1 i) (hz.2.1 j) (hp.2.1 j) (hu.2.1 j)) (abs_nonneg _)

end RAMLib.BoxSimplex

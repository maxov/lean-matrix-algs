import Algorithms.Graph.Congestion.Theory.Coupling

/-! Pairwise form of the weighted variance. Leaving it unnormalized
allows deletion and averaging to be charged separately. -/
noncomputable section
namespace GraphAlgorithms.Congestion
open Finset SC
variable {V I : Type} [Fintype V] [Fintype I] {w r : V → ℝ}
  {K : V → V → ℝ}

def scatter (w r : V → ℝ) (X Y : V → I → ℝ) :=
  ∑ u, w u * ∑ v, r v * energy (X u - Y v)

def movement (K : V → V → ℝ) (X : V → I → ℝ) :=
  ∑ u, ∑ v, K u v * energy (X u - X v)

def diffuse (w : V → ℝ) (K : V → V → ℝ) (X : V → I → ℝ) (u : V) (i : I) :=
  average w K (fun v => X v i) u

theorem energy_nn (x : I → ℝ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem scatter_nn (hw : ∀ u, 0 ≤ w u) (hr : ∀ u, 0 ≤ r u) (X Y : V → I → ℝ) :
    0 ≤ scatter w r X Y :=
  sum_nonneg fun u _ => mul_nonneg (hw u)
    (sum_nonneg fun v _ => mul_nonneg (hr v) (energy_nn _))

theorem movement_nn (hk : ∀ u v, 0 ≤ K u v) (X : V → I → ℝ) :
    0 ≤ movement K X := sum_nonneg fun u _ =>
      sum_nonneg fun v _ => mul_nonneg (hk u v) (energy_nn _)

theorem scatter_symm (w r : V → ℝ) (X Y : V → I → ℝ) :
    scatter w r X Y = scatter r w Y X := by
  simp only [scatter,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  rw [mul_left_comm]
  simp only [energy,Pi.sub_apply]
  congr 1
  simp only [sub_sq_comm (X v _) (Y u _)]

theorem Coupling.drop_energy (h : Coupling w K) (X : V → I → ℝ) (a : I → ℝ) :
    ∑ u, w u * energy (diffuse w K X u - a) + movement K X / 4 ≤
    ∑ u, w u * energy (X u - a) := by
  have le := sum_le_sum (s := univ) fun i _ => h.drop (fun v => X v i) (a i)
  rw [sum_add_distrib,← sum_div,sum_comm,
      sum_comm (f := fun i u => ∑ v, K u v * (X u i - X v i)^2),
      sum_comm (f := fun i u => w u * (X u i - a i)^2)] at le
  simp only [movement,energy,Pi.sub_apply,mul_sum,diffuse]
  convert le using 3
  exact sum_congr rfl fun u _ => sum_comm

theorem Coupling.one_side (h : Coupling w K) (X Y : V → I → ℝ) :
    scatter w w Y (diffuse w K X) + (∑ u, w u)*movement K X / 4 ≤
      scatter w w Y X := by
  rw [scatter_symm w w Y, scatter_symm w w Y X]
  have b := sum_le_sum (s := univ) fun u _ =>
    mul_le_mul_of_nonneg_left (h.drop_energy X (Y u)) (h.weight u)
  simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,← sum_mul] at b
  unfold scatter
  simp only [mul_sum] at b ⊢
  rw [sum_comm,sum_comm (f := fun u v => w u * (w v * energy (X u - Y v)))]
  simpa only [mul_left_comm] using b

theorem Coupling.scatter_drop (h : Coupling r K) (le : ∀ u, r u ≤ w u) (X : V → I → ℝ) :
    let Y := diffuse r K X
    scatter (w-r) w X X + (∑ u, r u)*movement K X / 2 ≤
      scatter w w X X - scatter r r Y Y := by
  let Y := diffuse r K X
  have x := h.one_side X X
  have y := h.one_side X Y
  rw [scatter_symm r r X] at x
  have a : scatter (w-r) w X X + scatter r w X X = scatter w w X X := by
    simp only [scatter,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_add_cancel]
  have b : scatter r r X X ≤ scatter r w X X := by
    apply sum_le_sum
    intro u _
    apply mul_le_mul_of_nonneg_left _ (h.weight u)
    exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (le v) (energy_nn _)
  change _ ≤ _ - scatter r r Y Y
  unfold Y at *
  linarith

end GraphAlgorithms.Congestion

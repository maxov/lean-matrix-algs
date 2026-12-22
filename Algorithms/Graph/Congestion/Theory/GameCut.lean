import Algorithms.Graph.Congestion.Theory.GameCall

/-! Accounting for vertices removed in a matching round. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset
variable {V E : Type} [DecidableEq V]

theorem sum_diff_inter (f : V → ℝ) (A B : Finset V) :
    ∑ v ∈ A \ B, f v + ∑ v ∈ A ∩ B, f v = ∑ v ∈ A, f v := by
  rw [← sum_union (by exact disjoint_left.mpr fun v hv h =>
    (mem_sdiff.mp hv).2 (mem_inter.mp h).2)]
  congr 2
  ext; simp

variable [Fintype E] [Fintype V] {G : Network V E} {P : V → V}
  {A W L : Finset V} {ε φ : ℝ}
  {S : Finset (V ⊕ Option Bool)} {j : E ⊕ Option Bool × V → ℝ}
  {nn : ∀ i v, v ∈ A → 0 ≤ G.gameSpokes P A W L ε φ i v}

theorem Fair.game_cut
    (h : (G.attach A (G.gameSpokes P A W L ε φ) nn).Fair
      (.inr source) (.inr sink) (1+ε) S j)
    (he : 0 ≤ ε) (small : ε ≤ 1/18) (hp : 0 < φ) (sub : W ⊆ A)
    (half : 2 * (∑ v ∈ W ∩ L, G.rootWeight P A v) ≤ G.weight P A) :
    let d := G.rootWeight P A
    let U := W \ leaves S
    (G.induced A).cut (A \ U) ≤ (G.induced A).cut (A \ W) +
      φ * ((∑ v ∈ W, d v) - (∑ v ∈ U, d v) + 3*ε*G.weight P A) ∧
    (∑ v ∈ W, d v) - (∑ v ∈ U, d v) ≤ 7/12 * G.weight P A := by
  let d := G.rootWeight P A
  let D := ∑ v ∈ A, d v
  let H := G.induced A
  let C := leaves S
  let U := W \ C
  let X := W ∩ L
  let Y := W \ L
  have nd (v : V) : 0 ≤ d v := G.degree_nonneg _ _
  have dn : 0 ≤ D := G.weight_nonneg P A
  have mono {B T : Finset V} (sub : B ⊆ T) : ∑ v ∈ B, d v ≤ ∑ v ∈ T, d v :=
    sum_le_sum_of_subset_of_nonneg sub (fun v _ _ => nd v)
  let s := G.gameSpokes P A W L ε φ source
  have calcS (B : Finset V) : ∑ v ∈ B, s v =
      φ * ∑ v ∈ B ∩ X, d v + ε*φ * ∑ v ∈ B, d v := by
    change ∑ v ∈ B, (φ * (if v ∈ X then d v else 0) + ε*φ*d v) = _
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_ite_mem]
  have xs : X ⊆ A := inter_subset_left.trans sub
  have ys : Y ⊆ A := sdiff_subset.trans sub
  have src : ∑ v ∈ A, s v ≤ φ*D := by
    rw [calcS,inter_eq_right.mpr xs]
    change 2 * (∑ v ∈ X, d v) ≤ D at half
    change φ*_ + ε*φ*D ≤ φ*D
    linarith [mul_le_mul_of_nonneg_left half hp.le,
      mul_le_mul_of_nonneg_right small (mul_nonneg hp.le dn),mul_nonneg hp.le dn]
  have sinkEq : ∑ v ∈ A ∩ C, G.gameSpokes P A W L ε φ sink v =
      12*φ * ∑ v ∈ Y ∩ C, d v := by
    change ∑ v ∈ A ∩ C, 12*φ * (if v ∈ Y then d v else 0) = _
    rw [← mul_sum,sum_ite_mem,inter_right_comm,inter_eq_right.mpr ys]
  have b := h.star_bounds (by positivity)
  change H.cut C + (∑ v ∈ A \ C, s v) +
    (∑ v ∈ A ∩ C, G.gameSpokes P A W L ε φ sink v) ≤ (1+ε)*∑ v ∈ A, s v at b
  rw [sinkEq,add_mul,one_mul] at b
  have pay : H.cut C + 12*φ * (∑ v ∈ Y ∩ C, d v) ≤
      φ*((∑ v ∈ W ∩ C, d v) + 2*ε*D) := by
    have q : ∑ v ∈ A ∩ C, s v ≤ φ * (∑ v ∈ W ∩ C, d v) + ε*φ*D := by
      rw [calcS]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (mono (fun _ hv => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).2).1,
          (mem_inter.mp (mem_inter.mp hv).1).2⟩)) hp.le)
        (mul_le_mul_of_nonneg_left (mono inter_subset_left) (by positivity))
    linarith [sum_diff_inter s A C,mul_le_mul_of_nonneg_left src he]
  have bal := sum_diff_inter d W C
  have union : A \ U = (A \ W) ∪ (C ∩ A) := by ext; simp [U]; tauto
  have cost := H.cut_union (A \ W) (C ∩ A)
  rw [← union, show H.cut (C ∩ A) = H.cut C from G.induced_cut_eq A C] at cost
  change H.cut (A \ U) ≤ H.cut (A \ W) + φ*((∑ v ∈ W, d v) - (∑ v ∈ U, d v) + 3*ε*D) ∧
    (∑ v ∈ W, d v) - (∑ v ∈ U, d v) ≤ 7/12 * D
  rw [show (∑ v ∈ W, d v) - (∑ v ∈ U, d v) = _ from sub_eq_of_eq_add' bal.symm]
  constructor
  · have ny : 0 ≤ ∑ v ∈ Y ∩ C, d v := sum_nonneg fun v _ => nd v
    linarith [mul_nonneg hp.le ny,mul_nonneg (mul_nonneg hp.le he) dn]
  have bound : 12*(∑ v ∈ Y ∩ C, d v) ≤ D := by
    apply le_of_mul_le_mul_left _ hp
    have nz : 0 ≤ ∑ v ∈ A \ C, s v :=
      sum_nonneg fun v hv => nn source v (mem_sdiff.mp hv).1
    have q : ∑ v ∈ A, s v ≤ (1/2+1/18)*φ*D := by
      rw [calcS,inter_eq_right.mpr xs]
      change 2 * (∑ v ∈ X, d v) ≤ D at half
      change φ*_ + ε*φ*D ≤ _
      linarith [mul_le_mul_of_nonneg_left half hp.le,
        mul_le_mul_of_nonneg_right small (mul_nonneg hp.le dn)]
    linarith [H.cut_nonneg C,mul_le_mul_of_nonneg_left src he,
      mul_le_mul_of_nonneg_right small (mul_nonneg hp.le dn),mul_nonneg hp.le dn]
  have split := sum_diff_inter d (W ∩ C) L
  rw [show (W ∩ C) \ L = Y ∩ C by ext; simp [Y]; tauto] at split
  change 2 * (∑ v ∈ W ∩ L, d v) ≤ D at half
  linarith [mono (inter_subset_inter (show W ∩ C ⊆ W from inter_subset_left) (Subset.refl L))]

end GraphAlgorithms.Congestion.Network

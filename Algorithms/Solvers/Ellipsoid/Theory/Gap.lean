module

public import Algorithms.Solvers.Ellipsoid.Theory.Dual
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A point away from a convex set admits a whole ball of separating
normals. The ball radius depends on the size of the set, independently
of the query point. Neither compactness nor an interior is needed. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
open Finset
variable {d : ℕ} {K : (Fin d → ℝ) → Prop} {v y : Fin d → ℝ} {R ρ ε t : ℝ}

private theorem open_ball_convex (y : Fin d → ℝ) (ε : ℝ) :
    Convex ℝ {z | (z-y) ⬝ᵥ (z-y) < ε^2} := by
  rw [convex_iff_openSegment_subset]
  rintro x (hx : (x-y) ⬝ᵥ (x-y) < ε^2) z (hz : (z-y) ⬝ᵥ (z-y) < ε^2) _
    ⟨a,b,ap,bp,sum,rfl⟩
  have repr : a • x + b • z - y = a • (x-y) + b • (z-y) := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,←add_smul,sum,one_smul]
  let u := x-y
  let w := z-y
  have nn : 0 ≤ (u-w) ⬝ᵥ (u-w) := sum_nonneg fun _ _ => mul_self_nonneg _
  have le : (a • u + b • w) ⬝ᵥ (a • u + b • w) ≤
      (a+b) * (a*(u ⬝ᵥ u)+b*(w ⬝ᵥ w)) := by
    rw [sub_dotProduct,dotProduct_sub u u w,dotProduct_sub w u w] at nn
    simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    linarith only [mul_nonneg (mul_pos ap bp).le nn]
  simp only [Set.mem_ofPred_eq,repr]
  rw [sum,one_mul] at le
  refine le.trans_lt ?_
  have h := add_lt_add (mul_lt_mul_of_pos_left hx ap) (mul_lt_mul_of_pos_left hz bp)
  rwa [←add_mul,sum,one_mul] at h

private theorem radial (v : Fin d → ℝ) :
    let z := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v
    z ⬝ᵥ z ≤ 1 ∧ z ⬝ᵥ v = Real.sqrt (v ⬝ᵥ v) := by
  by_cases zero : v = 0
  · simp [zero]
  have pos : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp zero))
  have sp := Real.sqrt_pos.mpr pos
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  rw [←mul_assoc,←sq,inv_pow,Real.sq_sqrt pos.le,inv_mul_cancel₀ pos.ne']
  refine ⟨le_rfl,?_⟩
  field_simp
  exact (Real.sq_sqrt pos.le).symm

private theorem unit_separator (ep : 0 < ε) (conv : Convex ℝ {x | K x})
    (far : ¬ Near K ε y) :
    ∃ u : Fin d → ℝ, u ⬝ᵥ u ≤ 1 ∧ ∀ x, K x → ε ≤ u ⬝ᵥ (y-x) := by
  by_cases empty : ¬ ∃ x, K x
  · exact ⟨0,by simp,fun x hx => False.elim (empty ⟨x,hx⟩)⟩
  obtain ⟨z,kz⟩ := not_not.mp empty
  have op : IsOpen {x | (x-y) ⬝ᵥ (x-y) < ε^2} := by
    refine isOpen_lt ?_ continuous_const
    exact continuous_finsetSum univ fun i _ =>
      ((continuous_apply i).sub continuous_const).mul ((continuous_apply i).sub continuous_const)
  obtain ⟨f,t,small,big⟩ := geometric_hahn_banach_open (open_ball_convex y ε) op conv
    (Set.disjoint_left.mpr fun x hx kx => far ⟨x,kx,by
      rw [← neg_sub x y,neg_dotProduct,dotProduct_neg,neg_neg]; exact le_of_lt hx⟩)
  let w := fun i : Fin d => f (Pi.single i 1)
  have repr (x : Fin d → ℝ) : f x = w ⬝ᵥ x := by
    have decomp : ∑ i, x i • (Pi.single i 1 : Fin d → ℝ) = x := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      f x = f (∑ i, x i • (Pi.single i 1 : Fin d → ℝ)) := by rw [decomp]
      _ = _ := by simp [map_sum,map_smul,dotProduct,w,mul_comm]
  have base := small y (by simp [sq_pos_of_pos ep])
  have nz : w ≠ 0 := by
    intro zero
    have lt := base.trans_le (big z kz)
    simp [repr,zero] at lt
  have pos : 0 < w ⬝ᵥ w := lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _)
    (Ne.symm (mt dotProduct_self_eq_zero.mp nz))
  let u := (Real.sqrt (w ⬝ᵥ w))⁻¹ • w
  obtain ⟨norm,dot⟩ := radial w
  refine ⟨-u,by simpa [u] using norm,fun x hx => ?_⟩
  rw [neg_dotProduct,←dotProduct_neg,neg_sub]
  have sp := Real.sqrt_pos.mpr pos
  have gap : 0 < u ⬝ᵥ (x-y) := by
    have lt := base.trans_le (big x hx)
    rw [repr,repr] at lt
    unfold u
    rw [smul_dotProduct,smul_eq_mul,dotProduct_sub]
    exact mul_pos (inv_pos.mpr sp) (sub_pos.mpr lt)
  by_contra! h
  have near : y + (u ⬝ᵥ (x-y)) • u ∈ {x | (x-y) ⬝ᵥ (x-y) < ε^2} := by
    simp only [Set.mem_ofPred_eq,add_sub_cancel_left,smul_dotProduct,dotProduct_smul,smul_eq_mul]
    rw [←mul_assoc,←sq]
    exact (mul_le_of_le_one_right (sq_nonneg _) norm).trans_lt
      ((sq_lt_sq₀ gap.le ep.le).mpr h)
  have lt := (small _ near).trans_le (big x hx)
  rw [repr,repr,dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_comm w u,dot] at lt
  unfold u at lt
  rw [smul_dotProduct,smul_eq_mul,dotProduct_sub,mul_comm _ (Real.sqrt _),
    ←mul_assoc,mul_inv_cancel₀ sp.ne',one_mul] at lt
  linarith


private theorem scale_unit (r : ℝ) (hv : v ⬝ᵥ v ≤ 1) :
    (r • v) ⬝ᵥ (r • v) ≤ r^2 := by
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,←mul_assoc,←sq]
  exact mul_le_of_le_one_right (sq_nonneg _) hv

/-- The center includes a radial component towards the query. It
cancels the loss from perturbing the pairing with the query, leaving
only the outer radius of K in the error bound. -/
theorem gap_ball (ep : 0 < ε) (rp : 0 ≤ R) (conv : Convex ℝ {x | K x})
    (outer : OuterBound K R) (far : ¬ Near K ε y)
    (p : 0 < ρ) (small : 2*ρ ≤ 1) (loss : t + 2*ρ*(R+ε) ≤ ε) :
    ∃ v, Inner (Gap K y t) ρ v := by
  obtain ⟨u,unit,sep⟩ := unit_separator ep conv far
  let w := (Real.sqrt (y ⬝ᵥ y))⁻¹ • y
  obtain ⟨nw,dot⟩ := radial y
  let a := 1-2*ρ
  have ap : 0 ≤ a := sub_nonneg.mpr small
  refine ⟨a • u + ρ • w,fun z hz => ?_⟩
  let h := z - (a • u + ρ • w)
  have change : (ρ • w + h) ⬝ᵥ (ρ • w + h) ≤ (2*ρ)^2 := by
    rw [two_mul]
    exact add_bound p.le p.le (scale_unit ρ nw) hz
  have repr : z = a • u + (ρ • w + h) := by
    unfold h
    rw [←add_assoc,add_comm _ (z-_),sub_add_cancel]
  rw [repr]
  constructor
  · have hle := add_bound ap (by positivity : 0 ≤ 2*ρ) (scale_unit a unit) change
    rw [show a+2*ρ=1 by unfold a; ring,one_pow] at hle
    exact hle
  · intro x hx
    have nn : 0 ≤ y ⬝ᵥ y := sum_nonneg fun _ _ => mul_self_nonneg _
    have le : 0 ≤ (ρ • w + h) ⬝ᵥ y := by
      have hy := (abs_le.mp (dot_bound p.le (Real.sqrt_nonneg _) hz (Real.sq_sqrt nn).symm.le)).1
      rw [add_dotProduct,smul_dotProduct,smul_eq_mul,show w ⬝ᵥ y = _ from dot]
      exact neg_le_iff_add_nonneg'.mp hy
    have bound := (abs_le.mp (dot_bound (by positivity : 0 ≤ 2*ρ) rp change (outer x hx))).2
    rw [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_sub (ρ • w + h)]
    have gain := mul_le_mul_of_nonneg_left (sep x hx) ap
    unfold a at *
    linarith only [gain,le,bound,loss]

end MatrixAlgorithms.Ellipsoid

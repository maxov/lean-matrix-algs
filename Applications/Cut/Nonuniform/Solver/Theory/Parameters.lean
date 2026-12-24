import Applications.Cut.Nonuniform.Solver.Theory.Cap

/-! Rational parameters for the bounded solve. A sum of reciprocals is
large enough for every positive entry. Zero entries contribute zero. -/
namespace SC.Solver
open Finset
variable {V : Type} [Fintype V] (C D : V → V → ℚ)

def mass (W : V → V → ℚ) := ∑ i, ∑ j, W i j

def scale (W : V → V → ℚ) := 1 + ∑ i, ∑ j, (W i j)⁻¹

def precision := ((scale C)⁻¹ / mass D) / 2

def padding := precision C D / (2 * (1 + mass C))

def capScale := (scale D)^2 / padding C D

def bound := scale D + 1 + capScale C D + padding C D

variable {C D}

theorem scale_one (hw : ∀ i j, 0 ≤ C i j) : 1 ≤ scale C :=
  le_add_of_nonneg_right (sum_nonneg fun i _ => sum_nonneg fun j _ =>
    inv_nonneg.mpr (hw i j))

theorem scale_inverse (hw : ∀ i j, 0 ≤ C i j) (i j) : (C i j)⁻¹ ≤ scale C := by
  have nonneg (x y) := inv_nonneg.mpr (hw x y)
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact (single_le_sum (f := fun y => (C i y)⁻¹) (fun y _ => nonneg i y) (mem_univ j)).trans
    (single_le_sum (f := fun x => ∑ y, (C x y)⁻¹)
      (fun x _ => sum_nonneg fun y _ => nonneg x y) (mem_univ i))

theorem scale_mul (hw : ∀ i j, 0 ≤ D i j) (i j) (h : 0 < D i j) :
    1 ≤ scale D * D i j :=
  (inv_mul_cancel₀ h.ne').symm.le.trans (mul_le_mul_of_nonneg_right (scale_inverse hw i j) h.le)

theorem scale_floor (hw : ∀ i j, 0 ≤ C i j) : (scale C)⁻¹ ≤ floorCapacity C := by
  unfold floorCapacity
  apply le_min'
  intro q hq
  rcases mem_insert.mp hq with rfl | h
  · exact inv_le_one_of_one_le₀ (scale_one hw)
  obtain ⟨hx,hp⟩ := mem_filter.mp h
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hx
  exact (inv_le_comm₀ (zero_lt_one.trans_le (scale_one hw)) hp).mpr (scale_inverse hw i j)

theorem mass_nonneg (hw : ∀ i j, 0 ≤ C i j) : 0 ≤ mass C :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => hw i j

variable (hc : ∀ i j, 0 ≤ C i j) (hd : ∀ i j, 0 ≤ D i j)
    (hD : ∃ i j, i ≠ j ∧ 0 < D i j)
include hc hd hD

theorem precision_spec : 0 < precision C D ∧ 2 * precision C D ≤ tolerance C D := by
  obtain ⟨i,j,_,h⟩ := hD
  have hp : 0 < mass D := sum_pos' (fun k _ => sum_nonneg fun l _ => hd k l)
    ⟨i,mem_univ _,sum_pos' (fun l _ => hd i l) ⟨j,mem_univ _,h⟩⟩
  have s := zero_lt_one.trans_le (scale_one hc)
  unfold precision
  refine ⟨by positivity,?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℚ) ≠ 0)]
  exact div_le_div_of_nonneg_right (scale_floor hc) hp.le

theorem padding_spec : 0 < padding C D ∧ 2 * padding C D * mass C ≤ precision C D := by
  have m := mass_nonneg hc
  have hp := (precision_spec hc hd hD).1
  have p : 0 < padding C D := by unfold padding; positivity
  have h : padding C D * (2 * (1 + mass C)) = precision C D :=
    div_mul_cancel₀ _ (by positivity)
  exact ⟨p,by linarith only [p,h]⟩

theorem scale_spec : 0 < capScale C D ∧ (scale D)^2 = padding C D * capScale C D ∧
    scale D + 1 ≤ bound C D ∧ capScale C D / 2 + padding C D ≤ bound C D := by
  have s := zero_lt_one.trans_le (scale_one hd)
  have p := (padding_spec hc hd hD).1
  have l : 0 < capScale C D := by unfold capScale; positivity
  refine ⟨l,(mul_div_cancel₀ _ p.ne').symm,?_,?_⟩ <;> unfold bound <;> linarith

end SC.Solver

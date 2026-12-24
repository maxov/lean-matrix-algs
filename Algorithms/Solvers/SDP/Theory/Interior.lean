import Algorithms.Solvers.SDP.Theory.Strict

/-! A positive gap allowance gives the joint system a quantitative
interior, even if the original constraints have no Slater point. -/
namespace MatrixAlgorithms.SDP.Joint
open Matrix Ellipsoid Form
variable {d n : ℕ} (P : Pencil d n) (c : Fin d → ℚ) (R S ε : ℚ)

def share := ε / (ε + overhead P c R S + width n R)
def reserve := share P c R S ε * width n R

variable {P c R S ε}

theorem share_spec (hR : 0 < R) (hS : 1 ≤ S) (he : 0 < ε) :
    let a := share P c R S ε
    0 < a ∧ a ≤ 1 ∧ a * overhead P c R S + reserve P c R S ε ≤ ε := by
  have s := zero_le_one.trans hS
  have w : 0 < width n R := Rat.cast_pos.mp (width_spec n hR).1
  have o : 0 ≤ overhead P c R S := by
    have m := mass_nonneg P.base
    have t := total_nonneg (P:=P) (c:=c) s
    unfold overhead
    positivity
  have hp : 0 < ε + overhead P c R S + width n R := by positivity
  have ha : 0 < share P c R S ε := div_pos he hp
  refine ⟨ha,(div_le_one hp).mpr (by linarith),?_⟩
  have h : share P c R S ε * (ε + overhead P c R S + width n R) = ε := div_mul_cancel₀ _ hp.ne'
  unfold reserve
  linarith only [h,mul_nonneg ha.le he.le]

private theorem val_mix {k : ℕ} (f : Form k) {a b : ℝ} (sum : a + b = 1)
    (x y : Fin k → ℝ) :
    val f (a • x + b • y) = a * val f x + b * val f y := by
  simp only [val,dotProduct_add,dotProduct_smul,smul_eq_mul]
  linear_combination -(f.1:ℝ) * sum

theorem interior (hR : 0 < R) (hS : 1 ≤ S) (he : 0 < ε) :
    ∃ w, InBox (extent P c R S) w ∧
      System.Margin (system P c R S ε) (reserve P c R S ε) w := by
  obtain ⟨x,bx,mx,gx⟩ := zero_bounded (P:=P) (c:=c) hR.le hS
  obtain ⟨y,by',my,gy⟩ := strict_bounded (P:=P) (c:=c) hR hS
  obtain ⟨ha,la,err⟩ := share_spec (P:=P) (c:=c) hR hS he
  let a : ℝ := share P c R S ε
  have pos : 0 ≤ a := Rat.cast_nonneg.mpr ha.le
  have pa : 0 ≤ 1-a := sub_nonneg.mpr (by unfold a; exact_mod_cast la)
  have sum : 1-a+a = 1 := sub_add_cancel _ _
  refine ⟨_,box_convex _ _ bx by' pa pos sum,?_⟩
  rw [system_margin,val_mix _ sum]
  constructor
  · have e : a * (overhead P c R S : ℝ) + reserve P c R S ε ≤ (ε:ℝ) := by
      unfold a
      exact_mod_cast err
    linarith only [mul_nonpos_of_nonneg_of_nonpos pa gx,mul_le_mul_of_nonneg_left gy pos,e]
  · intro B hB
    simpa only [reserve,Rat.cast_mul,mul_zero,zero_add,a] using
      (mx B hB).mix (my B hB) pa pos sum

def search (P : Pencil d n) (c : Fin d → ℚ) (R S ε : ℚ) :=
  System.find (system P c R S ε) (extent P c R S) (reserve P c R S ε)

theorem search_complete (hR : 0 < R) (hS : 1 ≤ S) (he : 0 < ε) :
    ∃ w, search P c R S ε = some w := by
  have b := (Rat.cast_nonneg.mpr hR.le).trans (extent_bounds (P:=P) (c:=c) hR.le
    (zero_le_one.trans hS)).1
  have w : 0 < width n R := Rat.cast_pos.mp (width_spec n hR).1
  obtain ⟨z,hz,h⟩ := interior (P:=P) (c:=c) hR hS he
  exact System.find_complete (Rat.cast_nonneg.mp b) (mul_pos (share_spec hR hS he).1 w) hz h

end MatrixAlgorithms.SDP.Joint

import Algorithms.Solvers.SDP.Theory.JointSpec

/-! Bounds for a zero-gap point. The box already bounds the primal
coordinates. Positivity and the trace budget bound every dual entry. -/
namespace MatrixAlgorithms.SDP.Joint
open Matrix Ellipsoid Form
variable {d n : ℕ} (P : Pencil d n) (c : Fin d → ℚ) (R S : ℚ)

def pad (i : Fin d) := |c i| + S * mass (P.coeff i) + 1
def total := ∑ i, pad P c S i

def extent := R + S + (mass P.base + 1) + total P c S + R * total P c S

def overhead := S * (mass P.base + 1) + S * mass P.base + R * total P c S

variable {P c R S}

theorem pad_bound (hS : 0 ≤ S) (i : Fin d) :
    |c i| + 1 ≤ pad P c S i := by
  unfold pad
  linarith only [mul_nonneg hS (mass_nonneg (P.coeff i))]

theorem pad_nonneg (hS : 0 ≤ S) (i : Fin d) : 0 ≤ pad P c S i :=
  (add_nonneg (abs_nonneg _) zero_le_one).trans (pad_bound hS i)

theorem pad_le (hS : 0 ≤ S) (i : Fin d) : pad P c S i ≤ total P c S :=
  Finset.single_le_sum (f := pad P c S) (fun j _ => pad_nonneg hS j) (Finset.mem_univ i)

theorem total_nonneg (hS : 0 ≤ S) : 0 ≤ total P c S :=
  Finset.sum_nonneg fun i _ => pad_nonneg hS i

theorem radius_bound (hR : 0 ≤ R) (hS : 0 ≤ S) :
    radius R (embed c) ≤ (R:ℝ) * total P c S := by
  unfold radius total
  rw [Rat.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (Rat.cast_nonneg.mpr hR)
  refine Finset.sum_le_sum fun i _ => ?_
  have h : |c i| ≤ pad P c S i := (le_add_of_nonneg_right zero_le_one).trans (pad_bound hS i)
  simpa [embed] using Rat.cast_le (K := ℝ) |>.mpr h

theorem residual_bound {Y : Block n ℝ} (hy : Y.PosSemidef) (cap : Y.trace ≤ S) (i : Fin d) :
    |P.residual (embed c) Y i| + 1 ≤ (pad P c S i : ℝ) := by
  simp only [pad,Rat.cast_add,Rat.cast_abs,Rat.cast_mul,Rat.cast_one]
  exact add_le_add_left ((abs_sub _ _).trans (add_le_add le_rfl
    (trace_mass _ (fun i j => (entry_bound hy i j).trans cap)))) _

theorem extent_bounds (hR : 0 ≤ R) (hS : 0 ≤ S) :
    let B := (extent P c R S : ℝ)
    R ≤ B ∧ S ≤ B ∧ (mass P.base : ℝ) + 1 + R * total P c S ≤ B ∧
    (total P c S : ℝ) ≤ B := by
  have t := total_nonneg (P := P) (c := c) hS
  dsimp only
  norm_cast
  unfold extent
  have m := mass_nonneg P.base
  have p := mul_nonneg hR t
  constructor
  · linarith
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem slack_bound (hR : 0 ≤ R) (hS : 1 ≤ S) {x : Fin d → ℝ} {t : ℝ} {Y : Block n ℝ}
    (h : P.Certificate (embed c) R S 0 x t Y) :
    t ≤ (mass P.base : ℝ) + (R:ℝ) * total P c S := by
  have s := zero_le_one.trans hS
  have a := (abs_le.mp (h.box.bound (embed c))).1
  have b := (abs_le.mp (trace_mass P.base (fun i j => (entry_bound h.dual i j).trans h.cap))).1
  have e : 0 ≤ radius R (P.residual (embed c) Y) :=
    mul_nonneg (Rat.cast_nonneg.mpr hR) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have g := h.gap
  rw [Pencil.lower] at g
  have r := radius_bound (P := P) (c := c) hR s
  have z := (abs_nonneg _).trans (h.box.bound (embed c))
  have u : (1:ℝ) ≤ S := by exact_mod_cast hS
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le u)
  linarith only [a,b,e,g,r,mul_le_mul_of_nonneg_right u (z.trans r)]

theorem zero_bounded (hR : 0 ≤ R) (hS : 1 ≤ S) :
    ∃ w, InBox (extent P c R S) w ∧ System.Margin (core P c R S) 0 w ∧
      val (gap P c R S) w ≤ 0 := by
  have hp := zero_lt_one.trans_le hS
  obtain ⟨x,t,Y,h⟩ := P.exists_certificate_zero (embed c) (Rat.cast_nonneg.mpr hR)
    (Rat.cast_pos.mpr hp)
  obtain ⟨bR,bS,bt,bu⟩ := extent_bounds (P:=P) (c:=c) hR hp.le
  refine ⟨_,inBox_point ?_ (fun i => (h.box i).trans bR) ?_
    (fun i j => (entry_bound h.dual i j).trans (h.cap.trans bS)),zero h⟩
  · rw [abs_of_nonneg h.slack]
    linarith only [slack_bound hR hS h,bt]
  · intro i
    rw [abs_abs]
    have e := (residual_bound (P:=P) (c:=c) h.dual h.cap i).trans
      ((Rat.cast_le.mpr (pad_le hp.le i)).trans bu)
    linarith only [e]

end MatrixAlgorithms.SDP.Joint

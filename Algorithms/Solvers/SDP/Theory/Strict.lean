import Algorithms.Solvers.SDP.Theory.Bounds

/-! A strict point of the joint constraints excluding the gap inequality. -/
namespace MatrixAlgorithms.SDP.Joint
open Matrix Ellipsoid Form
variable {d n : ℕ} {P : Pencil d n} {c : Fin d → ℚ} {R S : ℚ}

def width (n : ℕ) (R : ℚ) := R / ((R+1) * (n+1 : ℚ))

theorem width_spec (n : ℕ) (hR : 0 < R) :
    0 < (width n R : ℝ) ∧ (width n R : ℝ) ≤ R ∧
      (width n R : ℝ) ≤ 1 ∧ (width n R : ℝ) * n + (width n R : ℝ) ≤ 1 := by
  norm_cast
  have hp : 0 < width n R := by unfold width; positivity
  have le : width n R * n + width n R ≤ 1 := by
    rw [← mul_add_one,width]
    field_simp
    linarith
  refine ⟨hp,?_,?_,le⟩
  · unfold width
    exact div_le_self hR.le (one_le_mul_of_one_le_of_one_le (by linarith) (by simp))
  · linarith [mul_nonneg hp.le (Nat.cast_nonneg (α:=ℚ) n)]

theorem strict_bounded (hR : 0 < R) (hS : 1 ≤ S) :
    ∃ w, InBox (extent P c R S) w ∧ System.Margin (core P c R S) (width n R) w ∧
      val (gap P c R S) w ≤ overhead P c R S := by
  let r : ℝ := width n R
  let A : Block n ℝ := r • 1
  let t : ℝ := (mass P.base : ℝ) + 1
  let u : Fin d → ℝ := fun i => pad P c S i
  let w := point t 0 u A
  obtain ⟨pos,hr,one,cap⟩ := width_spec n hR
  have hs := zero_le_one.trans hS
  have s : (1:ℝ) ≤ S := by exact_mod_cast hS
  have ha : A.PosSemidef := PosSemidef.one.smul pos.le
  have sym : Aᵀ = A := by simp [A]
  have tr : A.trace + r ≤ S := by simpa [A,trace,r,mul_comm] using cap.trans s
  have tr' : A.trace ≤ S := (le_add_of_nonneg_right pos.le).trans tr
  have tm : 0 ≤ (mass P.base : ℝ) := Rat.cast_nonneg.mpr (mass_nonneg P.base)
  obtain ⟨bR,bS,bt,bu⟩ := extent_bounds (P:=P) (c:=c) hR.le hs
  have entry := fun i j => (entry_bound ha i j).trans tr'
  refine ⟨w,inBox_point ?_ ?_ ?_ (fun i j => (entry i j).trans bS),?_,?_⟩
  · rw [abs_of_nonneg (by dsimp [t]; positivity : 0 ≤ t)]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (Rat.cast_nonneg.mpr hR.le)
      (Rat.cast_nonneg.mpr (total_nonneg hs)))) bt
  · intro i
    simpa using (Rat.cast_nonneg.mpr hR.le).trans bR
  · intro i
    rw [abs_of_nonneg (Rat.cast_nonneg.mpr (pad_nonneg hs i) : 0 ≤ u i)]
    exact (Rat.cast_le.mpr (pad_le hs i)).trans bu
  · rw [core_margin]
    simp only [w,primal_point,slack_point,dual_point sym,aux_point]
    refine ⟨?_,?_,one.trans (le_add_of_nonneg_left tm),tr,fun i => ?_,fun i => ?_⟩
    · have eq : P.value 0 + t • (1 : Block n ℝ) - r • 1 =
          P.base.map (Rat.castHom ℝ) + (mass P.base : ℝ) • (1 : Block n ℝ) +
            (1-r) • (1 : Block n ℝ) := by
        simp [Pencil.value,t,add_smul,add_assoc,sub_eq_add_neg]
      rw [show (width n R : ℝ) = r from rfl,eq]
      exact (shift_mass P.base P.base_symm).add (PosSemidef.one.smul (sub_nonneg.mpr one))
    · rw [show A = (width n R : ℝ) • (1 : Block n ℝ) from rfl,sub_self]
      exact PosSemidef.zero
    · simpa using hr
    · exact (add_le_add_right one _).trans (residual_bound ha tr' i)
  · rw [gap_val]
    simp only [w,primal_point,slack_point,dual_point sym,aux_point,dotProduct_zero,zero_add]
    unfold overhead total
    push_cast
    exact add_le_add_left (add_le_add_right (abs_le.mp (trace_mass P.base entry)).2 _) _

end MatrixAlgorithms.SDP.Joint

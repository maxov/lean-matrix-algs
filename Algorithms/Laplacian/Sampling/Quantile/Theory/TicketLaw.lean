import Algorithms.Laplacian.Sampling.Quantile.Theory.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Joint law of inverse CDF sampling under two independent
unit-cube tapes. The density is one and the cube has volume one. -/
namespace GraphAlgorithms.Quantile
open MatrixAlgorithms (Vec)
noncomputable section
open MeasureTheory Elim
variable {n : ℕ} (w : Vec n) (hw : ∀ i, 0 < w i)

def box (f : Fin n → Fin n) : Set (Vec n) :=
  Set.pi Set.univ (fun i => Set.Ico (cum w (f i).val / cum w n)
    (cum w ((f i).val+1) / cum w n))

include hw in
theorem box_mem (f : Fin n → Fin n) (x : Vec n) :
    x ∈ box w f ↔ (∀ i, x i ∈ Set.Ico 0 1) ∧ ∀ i, InBin w (x i) (f i) := by
  have pos (i : Fin n) : 0 < cum w n := by
    rw [last]
    exact GraphAlgorithms.CliqueSample.total_pos _ (Nat.zero_lt_of_lt i.isLt) hw
  constructor
  · intro h
    have bin (i : Fin n) : InBin w (x i) (f i) :=
      ⟨(div_le_iff₀ (pos i)).mp (h i trivial).1,(lt_div_iff₀ (pos i)).mp (h i trivial).2⟩
    refine ⟨fun i => ?_,bin⟩
    have lo := (mono w hw (Nat.zero_le _)).trans (bin i).1
    rw [first] at lo
    have up := (bin i).2.trans_le (mono w hw (f i).isLt)
    exact ⟨nonneg_of_mul_nonneg_left lo (pos i),
      (mul_lt_mul_iff_left₀ (pos i)).mp (by simpa using up)⟩
  exact fun h i _ =>
    ⟨(div_le_iff₀ (pos i)).mpr (h.2 i).1,(lt_div_iff₀ (pos i)).mpr (h.2 i).2⟩

include hw in
theorem volume_box (f : Fin n → Fin n) :
    (volume (box w f)).toReal = ∏ i, w (f i) / GraphAlgorithms.CliqueSample.total w := by
  have le (i : Fin n) : cum w (f i).val / cum w n ≤ cum w ((f i).val+1) / cum w n :=
    div_le_div_of_nonneg_right (mono _ hw (by omega))
      (by rw [last]; exact (GraphAlgorithms.CliqueSample.total_pos _ (Nat.zero_lt_of_lt i.isLt) hw).le)
  rw [box,Real.volume_pi_Ico_toReal le]
  apply Finset.prod_congr rfl
  intro i _
  rw [← sub_div,succ,add_sub_cancel_left,last]

end
end GraphAlgorithms.Quantile

import GraphAlgorithms.Banked.QuantileRAM
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Joint law of the measured RAM execution under two independent
unit-cube tapes. The density is one and the cube has volume one. -/
namespace RealRAM.Quantile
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

def event (init : Input → Memory) (t : Tape n) : Set (Vec n × Vec n) :=
  {p | ∃ (hu : ∀ i, p.1 i ∈ Set.Ico 0 1) (hv : ∀ i, p.2 i ∈ Set.Ico 0 1),
    outputs.holds ⟨n,t⟩
      (run program emptyEnv (init ⟨n,w,p.1,p.2,hw,hu,hv⟩)).value}

/-- Valid for every input encoder, independent of initial scratch data. -/
theorem event_eq (init : Input → Memory) (ok : ∀ a, inputs.holds a (init a)) (t : Tape n) :
    event w hw init t =
      (box w (fun i => (t i).1)) ×ˢ (box (fun _ => 1) (fun i => (t i).2)) := by
  ext ⟨u,v⟩
  rw [Set.mem_prod,box_mem _ hw,box_mem _ (fun _ => one_pos)]
  constructor
  · rintro ⟨hu,hv,out⟩
    let a : Input := ⟨n,w,u,v,hw,hu,hv⟩
    have eq : answer a = ⟨n,t⟩ :=
      outputs.unique _ _ _ (measured a _ (ok a)).1 out
    have he : a.pairs = t := by
      change Output.mk n a.pairs = Output.mk n t at eq
      exact eq_of_heq (Output.mk.inj eq).2
    refine ⟨⟨hu,fun i => ?_⟩,hv,fun i => ?_⟩
    · rw [← he]; exact a.pick_spec false i
    rw [← he]; exact a.pick_spec true i
  · rintro ⟨⟨hu,h⟩,hv,g⟩
    let a : Input := ⟨n,w,u,v,hw,hu,hv⟩
    have eq : a.pairs = t := funext fun i =>
      Prod.ext ((a.pick_iff false i _).mpr (h i)) ((a.pick_iff true i _).mpr (g i))
    refine ⟨hu,hv,?_⟩
    rw [← eq]
    exact (measured a _ (ok a)).1

theorem law (init : Input → Memory) (ok : ∀ a, inputs.holds a (init a)) (t : Tape n) :
    ((volume.prod volume) (event w hw init t)).toReal = prob w t := by
  rw [event_eq _ _ _ ok,Measure.prod_prod,ENNReal.toReal_mul,
    volume_box _ hw,volume_box _ (fun _ => one_pos),← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp [GraphAlgorithms.CliqueSample.mass,GraphAlgorithms.CliqueSample.total,div_eq_mul_inv]

end
end RealRAM.Quantile

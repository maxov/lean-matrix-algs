import GraphAlgorithms.Banked.QuantileRAM
import GraphAlgorithms.TicketLaw

namespace GraphAlgorithms.Quantile
open RealRAM MeasureTheory Elim
noncomputable section
variable {n : ℕ} (w : Vec n) (hw : ∀ i, 0 < w i)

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
end GraphAlgorithms.Quantile

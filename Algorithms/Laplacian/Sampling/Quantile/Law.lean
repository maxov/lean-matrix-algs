import Algorithms.Laplacian.Sampling.Quantile.Run
import Algorithms.Laplacian.Sampling.Quantile.Theory.TicketLaw

/-! Joint volume of the two actually written index lists. The encoding of
tickets and the contents of all unrelated cells may vary with the input. -/
namespace GraphAlgorithms.Quantile.Machine
open MatrixAlgorithms Cslib.GenericRAM MeasureTheory Elim
noncomputable section
variable {n w p : ℕ} {v : Vec n} {hv : ∀ i, 0 < v i} {init : Input → D}

def Loaded (v : Vec n) (hv : ∀ i, 0 < v i) (p : ℕ) (init : Input → D) :=
  ∀ (x y : Vec n) (hx : ∀ i, x i ∈ Set.Ico 0 1) (hy : ∀ i, y i ∈ Set.Ico 0 1),
    let a : Input := ⟨n,v,x,y,hv,hx,hy⟩
    Source a p (init a)

def event (w p : ℕ) (v : Vec n) (hv : ∀ i, 0 < v i) (init : Input → D) (t : Tape n) :
    Set (Vec n × Vec n) :=
  {z | ∃ (hx : ∀ i, z.1 i ∈ Set.Ico 0 1) (hy : ∀ i, z.2 i ∈ Set.Ico 0 1), ∃ d c,
    Exec w program (init ⟨n,v,z.1,z.2,hv,hx,hy⟩) d c ∧ Pairs p t d}

theorem event_eq (ok : Loaded v hv p init) (fit : p+3*n+2 < 2^w) (t : Tape n) :
    event w p v hv init t =
      (box v (fun i => (t i).1)) ×ˢ (box (fun _ => 1) (fun i => (t i).2)) := by
  ext ⟨x,y⟩
  rw [Set.mem_prod,box_mem _ hv,box_mem _ (fun _ => one_pos)]
  constructor
  · rintro ⟨hx,hy,d,c,exec,out⟩
    let a : Input := ⟨n,v,x,y,hv,hx,hy⟩
    obtain ⟨e,⟨_,_,run⟩,ans,_⟩ := measured (ok x y hx hy) fit
    obtain rfl := (exec.unique run).1
    have he : a.pairs = t := by
      funext i
      exact Prod.ext (Fin.ext (Sum.inl.inj ((ans.fst i).symm.trans (out.fst i))))
        (Fin.ext (Sum.inl.inj ((ans.snd i).symm.trans (out.snd i))))
    refine ⟨⟨hx,fun i => ?_⟩,hy,fun i => ?_⟩
    · rw [← he]; exact a.pick_spec false i
    rw [← he]; exact a.pick_spec true i
  · rintro ⟨⟨hx,h⟩,hy,g⟩
    let a : Input := ⟨n,v,x,y,hv,hx,hy⟩
    have eq : a.pairs = t := funext fun i =>
      Prod.ext ((a.pick_iff false i _).mpr (h i)) ((a.pick_iff true i _).mpr (g i))
    obtain ⟨d,⟨c,_,run⟩,out,_⟩ := measured (ok x y hx hy) fit
    exact ⟨hx,hy,_,_,run,eq ▸ (show Pairs p a.pairs d from out)⟩

theorem law (ok : Loaded v hv p init) (fit : p+3*n+2 < 2^w) (t : Tape n) :
    ((volume.prod volume) (event w p v hv init t)).toReal = prob v t := by
  rw [event_eq ok fit,Measure.prod_prod,ENNReal.toReal_mul,
    volume_box _ hv,volume_box _ (fun _ => one_pos),← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  simp [CliqueSample.mass,CliqueSample.total,div_eq_mul_inv]

end
end GraphAlgorithms.Quantile.Machine

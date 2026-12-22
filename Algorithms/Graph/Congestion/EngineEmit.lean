import Algorithms.Graph.Congestion.EngineAdvance

/-! Append a sparse shipment as two leaf addresses and a field value. The cursor advances by exactly three cells. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

def cells (l : LayoutData V E) (e : Shipment V) : List (ℕ ⊕ ℝ) :=
  [.inl (l.id e.1),.inl (l.id e.2.1),.inr e.2.2]

def shipments (l : LayoutData V E) (xs : List (Shipment V)) := xs.flatMap (cells l)

omit [Fintype V] in
@[simp] theorem shipments_length (l : LayoutData V E) (zs : List (Shipment V)) :
    (shipments l zs).length = 3*zs.length := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [shipments,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ]
    change 3 + (shipments l zs).length = _
    omega

def emit : Code real 64 := RAMLib.Algebraic.Record.emit 50 1 [53,54,63]

theorem Ready.emit (h : Ready G w b l eng idx s o)
    (src : s.regs 53 = .inl (l.id x)) (dst : s.regs 54 = .inl (l.id y))
    (amt : s.regs 63 = .inr q) (fit : o+3 < 2^w) :
    ∃ t, Exec w Extractor.emit s t 6 ∧ Ready G w b l eng idx t (o+3) ∧
      OutputsSlice t.mem o (cells l (x,y,q)) ∧ ∀ j < o, t.mem j = s.mem j := by
  obtain ⟨t,e,last,paid,regs,mem⟩ := RAMLib.Algebraic.Record.emit_spec [53,54,63] h.output h.one
    (by decide) (by decide) fit
    (by simp [cells,src,dst,amt] : [53,54,63].map s.regs = cells l (x,y,q))
    (by simp [cells,RAMLib.Algebraic.Record.Valid,admissible,h.space.bound])
  have order := h.space.order
  have hi := h.space.work
  have upper := h.space.cuts
  have stack := h.bound
  have low := h.low
  have same (j) (hj : j < o) : t.mem j = s.mem j := mem j (.inl hj)
  have st : Ready G w b l eng idx t (o+3) := by
    refine ⟨h.space,external h.forest (fun j hj => same j (by omega)) ?_,
      h.fixed.keep (fun i hi => regs i (by omega)),h.supply.keep ?_,h.sink.keep ?_,
      h.queues.keep h.space (fun j _ hj => same j (by omega)),
      h.active.keep (regs 49 (by decide)) (fun j _ hj => same j (by omega)),
      stack,last,by omega⟩
    · intro i hi
      unfold reserved at hi
      exact regs i (by omega)
    · intro v
      have := h.space.first v
      exact same _ (by omega)
    intro v
    have := h.space.second v
    exact same _ (by omega)
  refine ⟨t,e,st,?_,same⟩
  simp only [cells,outputsSlice_cons]
  exact ⟨paid.1,paid.2.1,paid.2.2.1,by simp [OutputsSlice]⟩

end GraphAlgorithms.Congestion.Network.Extractor

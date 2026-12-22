import Algorithms.Graph.Congestion.EngineDebit

/-! Discard the active source precisely when its supply has been consumed. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

def advance : Code real 64 :=
  .branch (.test .eq ![55,63]) (.op (.alu .wordSub 49 ![49,1])) .skip

theorem Ready.advance (h : Ready G w b l eng idx s o) (active : eng.active = x::xs)
    {supply : V → ℝ} (old : s.regs 55 = .inr (supply x)) (amt : s.regs 63 = .inr q) :
    ∃ t, Exec w Extractor.advance s t 2 ∧
      Ready G w b l {eng with active := popSupply supply x xs q} idx t o ∧
      (∀ i : Fin 64, i ≠ 49 → t.regs i = s.regs i) ∧ t.mem = s.mem := by
  have test := eq_eval w old amt
  have bound := h.bound
  have stack := h.active
  rw [active] at stack bound
  rw [List.length_cons] at bound
  unfold popSupply
  split
  next eq =>
    have := h.space.work
    have := h.space.cuts.trans_lt h.space.fit
    obtain ⟨t,e,st,fr⟩ := stack.drop (w := w) h.one (by omega)
    have keep (i : Fin 64) (hi : i ≠ 49) := fr.reg i hi
    refine ⟨t,.branch_pos (test.trans (by simp [eq])) e,
      ⟨h.space,external h.forest (fun j _ => fr.mem j (by simp)) ?_,
        h.fixed.keep (fun i hi => keep i (by omega)),h.supply.keep (fun j => fr.mem _ (by simp)),
        h.sink.keep (fun j => fr.mem _ (by simp)),h.queues.keep h.space (fun j _ _ => fr.mem j (by simp)),
        st,?_,(keep 50 (by decide)).trans h.output,h.low⟩,keep,fr.mem_eq⟩
    · intro i hi
      unfold reserved at hi
      exact keep i (by omega)
    change l.stack+xs.length ≤ l.scratch
    omega
  next ne =>
    rw [← active]
    exact ⟨s,.branch_neg (test.trans (by simp [ne])) .skip,h,fun _ _ => rfl,rfl⟩

theorem Ready.index (h : Ready G w b l eng idx s o) :
    Ready G w b l {eng with index := idx} idx s o :=
  ⟨h.space,h.forest,h.fixed,h.supply,h.sink,h.queues,h.active,h.bound,h.output,h.low⟩

def settle : Code real 64 := .seq pay advance

variable [DecidableEq V]

def settled (eng : Engine V E) (idx : Index V) (x y : V) (xs : List V) (q : ℝ) : Engine V E :=
  {paid eng x y q with index := idx,active := popSupply eng.supply x xs q}

theorem Ready.settle (h : Ready G w b l eng idx s o) (ends : Ends l eng x y s)
    (active : eng.active = x::xs) (amt : s.regs 63 = .inr q) :
    ∃ t, Exec w Extractor.settle s t 8 ∧ Ready G w b l (settled eng idx x y xs q) idx t o ∧
      t.regs 53 = .inl (l.id x) ∧ t.regs 54 = .inl (l.id y) ∧ t.regs 63 = .inr q ∧
      ∀ j ≥ l.output, t.mem j = s.mem j := by
  obtain ⟨m,e,next,keep,mem⟩ := h.pay ends amt
  obtain ⟨t,run,st,reg,fr⟩ := next.advance (x := x) (supply := eng.supply) (xs := xs)
    active ((keep 55 (by decide) (by decide)).trans ends.supply)
    ((keep 63 (by decide) (by decide)).trans amt)
  have := h.space.active
  have := h.space.work
  have := h.space.cuts
  exact ⟨t,e.seq run,st.index,
    (reg 53 (by decide)).trans ((keep 53 (by decide) (by decide)).trans ends.source),
    (reg 54 (by decide)).trans ((keep 54 (by decide) (by decide)).trans ends.target),
    (reg 63 (by decide)).trans ((keep 63 (by decide) (by decide)).trans amt),
    fun j hj => (congrFun fr j).trans (mem j (by omega))⟩

end GraphAlgorithms.Congestion.Network.Extractor

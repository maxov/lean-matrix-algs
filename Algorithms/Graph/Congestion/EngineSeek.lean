import Algorithms.Graph.Congestion.EngineState

/-! Run a root query without disturbing the balances, current queue item, or previous shipments. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

def rootQuery : Code real 64 := call (Machine.sub Machine.accessPath)

variable [Fintype E]

theorem Ready.seek (h : Ready G w b l eng idx s o)
    (forest : G.Forest f F) (ok : G.Indexed f F idx D)
    (ptr : s.regs 18 = .inl (l.id x)) :
    let res := seekRoot idx b (Fintype.card V) x
    ∃ t, ExecWithin w rootQuery s t (Machine.cost b res.2.2) ∧
      Ready G w b l eng res.1 t o ∧ t.regs 16 = .inl (l.id res.2.1) ∧
      (∀ i : Fin 64, 45 ≤ i.val → t.regs i = s.regs i) ∧
      ∀ j ≥ l.start, t.mem j = s.mem j := by
  obtain ⟨cost,valid,_⟩ := ok.holds
  obtain ⟨v,y,run,out,_,_,_,mem⟩ :=
    Machine.accessPath_spec (x := x) forest.rooted valid h.space.size h.forest ptr
  obtain ⟨m,e,eq,_⟩ := RAMLib.Registers.invokeWithin (by decide : 40 ≤ 45) (x := bank s) run.within
  subst v
  obtain ⟨t,ex,eq,keep⟩ := RAMLib.Registers.invokeWithin (by decide : 45 ≤ 64) (x := s) e
  subst m
  have frame (j) (hj : l.start ≤ j) : t.mem j = s.mem j :=
    mem j (((Nat.add_le_add_left (h.forest.space.sep x) l.forest).trans
      (PathStore.link_below l.tree l.forest x).le).trans hj)
  refine ⟨t,ex,h.frame out.toStored (fun i hi => keep i (by omega)) (fun j hj _ => frame j hj),
    ?_,keep,frame⟩
  simp only [seekRoot,Index.view,out.last,Option.getD_some]
  exact out.key

theorem Ready.link (h : Ready G w b l eng idx s o)
    (forest : G.Forest f (insert i F)) (ok : G.Indexed f F idx D) (off : i ∉ F)
    (src : s.regs 18 = .inl (l.id (G.tailAt f i)))
    (val : s.regs 40 = .inr |f i|) (dst : s.regs 41 = .inl (l.id (G.headAt f i))) :
    let res := weightedLink idx b (Fintype.card V) (G.tailAt f i) (G.headAt f i) |f i|
    ∃ t, ExecWithin w (call Machine.linkWeighted) s t (Machine.cost b res.2+35) ∧
      Ready G w b l eng res.1 t o ∧
      (∀ i : Fin 64, 45 ≤ i.val → t.regs i = s.regs i) ∧
      ∀ j ≥ l.start, t.mem j = s.mem j := by
  obtain ⟨cost,valid,_⟩ := ok.holds
  obtain ⟨m,e,out,_,mem⟩ := Machine.linkWeighted_spec (z := bank s)
    (forest.splice off) valid h.space.size h.forest src val dst
  obtain ⟨t,ex,eq,keep⟩ := RAMLib.Registers.invokeWithin (by decide : 45 ≤ 64) (x := s) e
  subst m
  exact ⟨t,ex,h.frame out (fun i hi => keep i (by omega)) (fun j hj _ => mem j hj),keep,mem⟩

end GraphAlgorithms.Congestion.Network.Extractor

import Algorithms.Graph.Congestion.EngineOrient

/-! Scan a sparse signed edge vector into the engine's outgoing lists. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : Full} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]
variable [Fintype E] {bals targets : V → ℝ}
variable {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
variable [DecidableEq V]

def edgeData (G : Network V E) (l : LayoutData V E) (f : E → ℝ) :=
  (G.flowStack f).reverse.flatMap (rawEdge G l f)

theorem edge_length (G : Network V E) (l : LayoutData V E) (f : E → ℝ) :
    (edgeData G l f).length = (live f).card * 4 := by
  rw [edgeData,RAMLib.Algebraic.Record.cells_length (n := 4) _ (fun _ => rfl),
    List.length_reverse,flowStack_length]

def scatterEdges : Code real 65 :=
  RAMLib.Algebraic.Record.collect 44 1 9 [3,4,5,6] orient

theorem Staged.done (st : Staged G l f (G.flowStack f) s) :
    Queues G l (G.pool f) (part s) := by
  have off (i : E) (no : i ∉ (G.flowStack f)) : f i = 0 := by simpa using no
  unfold Staged at st
  rw [Column.overlay_eq (fun i hi => by simp [tag,pool,off i hi]),
    Column.overlay_eq (fun i hi => by simp [magnitude,pool,off i hi])] at st
  exact ⟨links G f,st.linked,st.heads,st.links,st.tags,st.values⟩

theorem scatterEdges_spec (space : Space w b l) (st : Staged G l f [] s)
    (one : s.regs 1 = .inl 1) (dir : s.regs 47 = .inl l.buckets) (zero : s.regs 62 = .inr 0)
    (ptr : s.regs 44 = .inl p) (stop : s.regs 9 = .inl (p+(edgeData G l f).length))
    (sep : l.stack ≤ p) (room : p+(edgeData G l f).length < 2^w)
    (input : OutputsSlice s.mem p (edgeData G l f)) :
    ∃ t, ExecWithin w scatterEdges s t ((live f).card*22+2) ∧
      Queues G l (G.pool f) (part t) ∧ t.regs 44 = .inl (p+(edgeData G l f).length) ∧
      RAMLib.Frame (M := real) (insert 44 edgeRegs) (Set.Ico l.buckets l.stack) s t := by
  let I (es : List E) (s : Full) :=
    Staged G l f es s ∧ s.regs 47 = .inl l.buckets ∧ s.regs 62 = .inr 0
  have valid (i : E) : RAMLib.Algebraic.Record.Valid w (rawEdge G l f i) := by
    have := space.pool.nodes i
    have := space.pool.fit
    simp [RAMLib.Algebraic.Record.Valid,rawEdge,admissible,space.bound]
    omega
  obtain ⟨t,ex,done,last,fr⟩ := RAMLib.Algebraic.Record.collect_spec
    (R := edgeRegs) (W := Set.Ico l.buckets l.stack) (body := orient) (b := 12)
    (is := [3,4,5,6]) (xs := (G.flowStack f)) I (fun _ => rfl) (by decide)
    valid (by decide) (by simp [edgeRegs]) (by simp [edgeRegs]) (fun _ hj => hj.2.trans_le sep)
    (by
      rintro es u v ⟨st,d,z⟩ h
      exact ⟨BucketTable.Holds.keep st space.pool (fun j _ _ => congrFun h.mem_eq j),
        (h.reg 47 (by decide)).trans d,(h.reg 62 (by decide)).trans z⟩)
    (by
      rintro i es u suf ⟨st,d,z⟩ o data
      have nz := (mem_flowStack G f i).mp (suf.subset (List.mem_cons_self ..))
      obtain ⟨v,e,out,h⟩ := st.orient_run space nz (suf.nodup (G.flowStack_unique f)) o d z data
      exact ⟨v,e,⟨out,(h.reg 47 (by simp [edgeRegs])).trans d,(h.reg 62 (by simp [edgeRegs])).trans z⟩,h⟩)
    ⟨st,dir,zero⟩ ptr one stop room input
  rw [flowStack_length] at ex
  exact ⟨t,ex,done.1.done,last,fr⟩

end GraphAlgorithms.Congestion.Network.Extractor

import Algorithms.Graph.Congestion.EngineSend

/-! Look up the outgoing edge at a root and seek the root of its head. Keep all information needed for either branch. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

def inspectEdge : Code real 64 :=
  .seq readQueue <| .seq (.op (.copy 18 60)) rootQuery

def chooseEdge (r : Fin 64) : Code real 64 :=
  .seq (.op (.copy 18 r)) <| .seq (.op (.copy 40 61)) (.op (.copy 41 60))

theorem Ready.chooseEdge (h : Ready G w b l eng idx s o)
    (top : Top G l eng.pool v i es s) {r : Fin 64} (src : s.regs r = .inl (l.id x)) :
    ∃ t, Exec w (Extractor.chooseEdge r) s t 3 ∧ Ready G w b l eng idx t o ∧
      Top G l eng.pool v i es t ∧ t.regs 18 = .inl (l.id x) ∧
      t.regs 40 = .inr (magnitude eng.pool i) ∧ t.regs 41 = .inl (label G l eng.pool i) ∧
      t.mem = s.mem := by
  let t := ((s.set 18 (.inl (l.id x))).set 40 (.inr (magnitude eng.pool i))).set 41
    (.inl (label G l eng.pool i))
  have keep (j : Fin 64) (hj : j ≠ 18) (hk : j ≠ 40) (ht : j ≠ 41) : t.regs j = s.regs j :=
    by simp [t,Data.set,hj,hk,ht]
  refine ⟨t,(exec_copy src (h.space.bound x)).seq
    ((exec_realCopy (a := 61) (u := magnitude eng.pool i) (by exact top.val)).seq
      (exec_copy (a := 60) (n := label G l eng.pool i) (by exact top.key) (h.space.bound _))),
    h.regs rfl ?_,top.keep (fun j hj hk => keep j (by omega) (by omega) (by omega)),rfl,rfl,rfl,rfl⟩
  intro j hj
  unfold stable reserved at hj
  exact keep j (by omega) (by omega) (by omega)

variable [Fintype E]

theorem Ready.inspectEdge (h : Ready G w b l eng idx s o)
    (forest : G.Forest f F) (ok : G.Indexed f F idx D)
    (nz : eng.pool.value i ≠ 0) (hd : eng.pool.queues v = i::es)
    (src : s.regs 54 = .inl (l.id v)) :
    let res := seekRoot idx b (Fintype.card V) (G.headAt eng.pool.value i)
    ∃ t, ExecWithin w Extractor.inspectEdge s t (Machine.cost b res.2.2 + 8) ∧
      Ready G w b l eng res.1 t o ∧ Top G l eng.pool v i es t ∧
      t.regs 54 = .inl (l.id v) ∧ t.regs 16 = .inl (l.id res.2.1) ∧
      ∀ j ≥ l.start, t.mem j = s.mem j := by
  obtain ⟨u,e,top,mem,regs⟩ := h.queues.read h.space nz hd h.fixed.buckets src h.one
  let x := G.headAt eng.pool.value i
  let m := u.set 18 (.inl (l.id x))
  have cp := exec_copy (dst := 18) (show u.regs 60 = .inl (l.id x) from top.key) (h.space.bound x)
  have ready := h.regs (t := m) mem (by
    intro j hj
    unfold stable reserved at hj
    simp [m,Data.set,show j ≠ 18 by omega,regs j (by omega)])
  obtain ⟨t,ex,out,key,keep,frame⟩ := ready.seek (x := x) forest ok (by simp [m,Data.set])
  refine ⟨t,(e.within.seq (cp.within.seq ex)).mono (by unfold x; omega),out,top.keep ?_,
    (keep 54 (by decide)).trans ((regs 54 (by decide)).trans src),key,
    fun j hj => (frame j hj).trans (congrFun mem j)⟩
  intro j hj _
  rw [keep j (by omega)]
  simp [m,Data.set,show j ≠ 18 by omega]

end GraphAlgorithms.Congestion.Network.Extractor

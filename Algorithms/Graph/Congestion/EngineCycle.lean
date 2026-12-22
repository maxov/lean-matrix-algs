import Algorithms.Graph.Congestion.EngineEdge

/-! Cancel a cycle by reducing its tree path, then decreasing or removing the unique non-tree edge. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

def cycle : Code real 64 := .seq (chooseEdge 60) (.seq reduce cancel)

def connect : Code real 64 :=
  .seq (chooseEdge 54) (.seq (call Machine.linkWeighted) (.op (.store 57 59)))

def extend : Code real 64 :=
  .branch (.test .wordEq ![16,54]) cycle connect

theorem Space.output_after (h : Space w b l) : l.stack ≤ l.output := by
  have := h.active
  have := h.work
  have := h.cuts
  omega

variable [DecidableEq V] [Fintype E]

theorem Ready.cycle (h : Ready G w b l eng idx s o)
    (forest : G.Forest f F) (ok : G.Indexed f F idx D)
    (top : Top G l eng.pool v i es s) (j : ℕ) :
    let x := G.headAt eng.pool.value i
    let out := extendStep eng idx b (Fintype.card V) v x v i j
    ∃ t, ExecWithin w Extractor.cycle s t
      (allowance b + fee b out.cuts (out.splices-j)) ∧ Performed G w b l out s t o := by
  let x := G.headAt eng.pool.value i
  let r := subtractPath idx b (Fintype.card V) x (magnitude eng.pool i)
  obtain ⟨u,e,ready,queue,ptr,cap,_,mem⟩ := h.chooseEdge (x := x) top top.key
  obtain ⟨m,ex,st,amt,keep,frame⟩ := ready.reduce forest ok ptr cap
  have bd : r.amount ≤ magnitude eng.pool i := by
    change capBy (magnitude eng.pool i) (DynamicForest.drain (idx.view b (Fintype.card V) x) (magnitude eng.pool i)).before ≤ _
    generalize (DynamicForest.drain _ _).before = opt
    cases opt with
    | none => exact le_rfl
    | some p => exact min_le_left ..
  obtain ⟨t,run,queues,fr,regs⟩ := st.queues.cancel_run h.space
    (queue.keep (fun i hi hj => keep i (by omega) (by omega))) amt bd
  have next := st.replacePool queues (fun i hi => regs i (by unfold stable reserved at hi; omega)) fr
  simp only [extendStep]
  refine ⟨t,(e.within.seq (ex.seq run)).mono ?_,
    ⟨next.index,by simp [shipments,OutputsSlice],?_⟩⟩
  · change 3+(reduceCost b r.removed.length r.splices + 4) ≤
      allowance b + fee b r.removed.length (j+r.splices-j)
    rw [Nat.add_sub_cancel_left]
    exact le_trans (by omega : _ ≤ reduceCost b r.removed.length r.splices + 17)
      (reduction_fee ..)
  intro n lo _
  exact (fr n (.inr (h.space.output_after.trans lo))).trans ((frame n lo).trans (congrFun mem n))

end GraphAlgorithms.Congestion.Network.Extractor

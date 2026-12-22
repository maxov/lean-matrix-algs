import Algorithms.Graph.Congestion.EngineBranch

/-! One nonempty iteration of the RAM extractor agrees with the indexed phase, including the optional shipment and updated queues. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

variable [DecidableEq V] [Fintype E]

theorem step_spec (h : Ready G w b l eng eng.index s o) (ok : G.Running eng f F D)
    (active : eng.active = x::xs) (fit : o+3 < 2^w) :
    ∃ out t, G.phase eng b (Fintype.card V) = some out ∧
      ExecWithin w step s t (stepCost b out.cuts out.splices) ∧ Performed G w b l out s t o := by
  obtain ⟨m,ex,st,ends,mem⟩ := h.survey ok.forest ok.index active
  have next := ok.index.seekRoot ok.forest h.space.size x
  rw [phase,active]
  dsimp only
  generalize seekRoot eng.index b (Fintype.card V) x = r at next ex st ends ⊢
  obtain ⟨idx,v,j⟩ := r
  obtain ⟨root,L,index,_⟩ := next
  dsimp only at root index ex st ends ⊢
  have test := lt_eval w st.fixed.zero ends.sink
  by_cases ht : 0 < eng.sink v
  · rw [ite_eq_left ht]
    let z := sendStep eng idx b (Fintype.card V) x v xs j
    obtain ⟨t,run,ans⟩ := st.send ok.forest index ends active fit j
    refine ⟨z,t,rfl,(ex.seq (Cslib.Program.ExecWithin.branch_pos
      (test.trans (by simp [ht])) run)).mono ?_,ans.before h.space mem⟩
    have le : j ≤ z.splices := Nat.le_add_right ..
    change Machine.cost b j+8 + (allowance b+1+fee b z.cuts (z.splices-j)+1) ≤
      stepCost b z.cuts z.splices
    rw [stepCost,fee_split le]
    unfold Machine.cost
    omega
  rw [ite_eq_right ht]
  have hs := lt_of_le_of_ne (ok.hb x) ((ok.list.mem x).mp (by simp [active])).symm
  obtain ⟨i,es,hd⟩ := ok.nonempty hs ht root
  have rt : G.root f F v := root.symm ▸ (ok.forest.query x).2.1
  rw [hd]
  dsimp only
  obtain ⟨t,run,ans,le⟩ := st.followEdge ok index hd ends.target rt j
  let u := G.headAt eng.pool.value i
  let r := seekRoot idx b (Fintype.card V) u
  let z := extendStep eng r.1 b (Fintype.card V) v u r.2.1 i (j+r.2.2)
  refine ⟨z,t,rfl,(ex.seq (Cslib.Program.ExecWithin.branch_neg
    (test.trans (by simp [ht])) run)).mono ?_,ans.before h.space mem⟩
  change Machine.cost b j+8 + (allowance b+12+fee b z.cuts (z.splices-j)+2) ≤
    stepCost b z.cuts z.splices
  change j ≤ z.splices at le
  rw [stepCost,fee_split le]
  unfold Machine.cost
  omega

end GraphAlgorithms.Congestion.Network.Extractor

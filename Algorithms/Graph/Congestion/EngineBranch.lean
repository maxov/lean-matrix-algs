import Algorithms.Graph.Congestion.EngineConnect

/-! Branch on absorption at the root. Every queued-edge read is justified by the supply inequality. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

variable {out : EngineStep V E}

theorem Performed.before (h : Performed G w b l out t u o)
    (space : Space w b l) (mem : ∀ j ≥ l.start, t.mem j = s.mem j) :
    Performed G w b l out s u o := by
  have ord := space.order
  have low := space.output_after
  exact ⟨h.ready,h.result,fun j lo hi => (h.frame j lo hi).trans (mem j (by omega))⟩

def followEdge : Code real 64 := .seq inspectEdge extend

def choose : Code real 64 :=
  .branch (.test .lt ![62,56]) send followEdge

def step : Code real 64 := .seq survey choose

def stepCost (b d j : ℕ) := allowance b + 24 + fee b d j

omit [Fintype V] in
theorem fee_split {d n j : ℕ} (le : n ≤ j) :
    fee b d j = (Machine.stepCost b+2)*n + fee b d (j-n) := by
  conv_lhs => rw [fee,← Nat.add_sub_of_le le]
  rw [fee,Nat.mul_add (Machine.stepCost b+2)]
  omega

variable [DecidableEq V] [Fintype E]

omit [Fintype V] [Fintype E] in
theorem extend_le (eng : Engine V E) (idx : Index V) (b n : ℕ) (x y v : V) (i : E) (j : ℕ) :
    j ≤ (extendStep eng idx b n x y v i j).splices := by
  unfold extendStep
  split <;> exact Nat.le_add_right ..

theorem Ready.followEdge (h : Ready G w b l eng idx s o)
    (ok : G.Running eng f F D) {L : V → V → Prop} (index : G.Indexed f F idx L)
    (hd : eng.pool.queues v = i::es) (src : s.regs 54 = .inl (l.id v))
    (rt : G.root f F v) (j : ℕ) :
    let x := G.headAt eng.pool.value i
    let res := seekRoot idx b (Fintype.card V) x
    let out := extendStep eng res.1 b (Fintype.card V) v x res.2.1 i (j+res.2.2)
    ∃ t, ExecWithin w Extractor.followEdge s t
      (allowance b + 12 + fee b out.cuts (out.splices-j)) ∧ Performed G w b l out s t o ∧
      j ≤ out.splices := by
  let x := G.headAt eng.pool.value i
  obtain ⟨⟨nz,_⟩,_,val⟩ := ok.queues.head hd
  obtain ⟨m,e,st,top,addr,root,mem⟩ := h.inspectEdge ok.forest index (val.symm ▸ nz) hd src
  have next := index.seekRoot ok.forest h.space.size x
  dsimp only
  generalize hr : seekRoot idx b (Fintype.card V) (G.headAt eng.pool.value i) = r at st e root ⊢
  unfold x at next
  rw [hr] at next
  obtain ⟨c,y,n⟩ := r
  obtain ⟨eq,M,valid,_⟩ := next
  dsimp only at eq valid st e root ⊢
  subst y
  obtain ⟨t,run,ans⟩ := st.extend ok.forest valid ok.queues top addr rt root (j+n)
  let z := extendStep eng c b (Fintype.card V) v x (G.query f F x).1 i (j+n)
  have le : j+n ≤ z.splices := extend_le ..
  refine ⟨t,(e.seq run).mono ?_,ans.before h.space mem,le_trans (Nat.le_add_right ..) le⟩
  change Machine.cost b n + 8 + (allowance b + fee b z.cuts (z.splices-(j+n)) + 2) ≤
    allowance b + 12 + fee b z.cuts (z.splices-j)
  rw [fee_split (n := n) (by omega : n ≤ z.splices-j), Nat.sub_sub]
  unfold Machine.cost
  omega

end GraphAlgorithms.Congestion.Network.Extractor

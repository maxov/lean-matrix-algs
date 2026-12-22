import Algorithms.Graph.Congestion.EngineCycle

/-! Install a new edge when the two roots are distinct. Only a cycle can consume flow without adding a link. -/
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

theorem Ready.connect (h : Ready G w b l eng idx s o)
    (forest : G.Forest f F) (ok : G.Indexed f F idx D) (queue : G.Queued f F eng.pool)
    (top : Top G l eng.pool v i es s) (src : s.regs 54 = .inl (l.id v))
    (root : G.root f F v)
    (ne : (G.query f F (G.headAt eng.pool.value i)).1 ≠ v) (j : ℕ) :
    let x := G.headAt eng.pool.value i
    let out := extendStep eng idx b (Fintype.card V) v x (G.query f F x).1 i j
    ∃ t, ExecWithin w Extractor.connect s t
      (allowance b + fee b out.cuts (out.splices-j)) ∧ Performed G w b l out s t o := by
  obtain ⟨⟨nz,off⟩,tail,val⟩ := queue.head top.head
  have head : G.headAt eng.pool.value i = G.headAt f i := by simp [headAt,val]
  have key : magnitude eng.pool i = |f i| := by rw [magnitude,val]
  subst v
  have query := forest.query (G.headAt f i)
  have dis : ¬G.follows f F (G.headAt f i) (G.tailAt f i) := by
    rw [head] at ne
    exact fun hit => ne (forest.same_root query.1 hit query.2.1 root)
  rw [head] at ne
  have linked := forest.link nz root dis
  obtain ⟨u,e,ready,old,ptr,cap,dst,mem⟩ := h.chooseEdge top src
  rw [key] at cap
  rw [label,head] at dst
  obtain ⟨m,ex,st,keep,frame⟩ := ready.link linked ok off ptr cap dst
  obtain ⟨t,run,queues,fr⟩ := st.queues.pop h.space
    (old.keep (fun i hi _ => keep i (by omega)))
  have same (n) (hn : n < l.buckets ∨ l.stack ≤ n) : t.mem n = m.mem n := by
    have := h.space.pool.rows (G.tailAt f i)
    exact fr.mem n (by simp; omega)
  have next := st.replacePool queues (fun n _ => fr.reg n (by simp)) same
  simp only [extendStep,ne,ite_false,head,val]
  refine ⟨t,(e.within.seq (ex.seq run.within)).mono ?_,
    ⟨next.index,by simp [shipments,OutputsSlice],?_⟩⟩
  · simp only [fee,Nat.add_sub_cancel_left,Nat.mul_zero,zero_add,Machine.cost,allowance]
    omega
  intro n lo _
  have ord := h.space.order
  have low := h.space.output_after.trans lo
  exact (same n (.inr low)).trans ((frame n (by omega)).trans (congrFun mem n))

theorem Ready.extend (h : Ready G w b l eng idx s o)
    (forest : G.Forest f F) (ok : G.Indexed f F idx D) (queue : G.Queued f F eng.pool)
    (top : Top G l eng.pool v i es s) (src : s.regs 54 = .inl (l.id v))
    (root : G.root f F v)
    (target : s.regs 16 = .inl (l.id (G.query f F (G.headAt eng.pool.value i)).1)) (j : ℕ) :
    let x := G.headAt eng.pool.value i
    let out := extendStep eng idx b (Fintype.card V) v x (G.query f F x).1 i j
    ∃ t, ExecWithin w Extractor.extend s t
      (allowance b + fee b out.cuts (out.splices-j) + 2) ∧ Performed G w b l out s t o := by
  let x := G.headAt eng.pool.value i
  have test := wordEq_eval (h.space.bound _) (h.space.bound _) target src
  dsimp only
  by_cases eq : (G.query f F (G.headAt eng.pool.value i)).1 = v
  · rw [eq]
    obtain ⟨t,run,ans⟩ := h.cycle forest ok top j
    refine ⟨t,?_,ans⟩
    exact (Cslib.Program.ExecWithin.branch_pos (test.trans (by simp [eq])) run).mono (by omega)
  obtain ⟨t,run,ans⟩ := h.connect forest ok queue top src root eq j
  exact ⟨t,.branch_neg (test.trans (by simp [l.inj.ne eq])) run,ans⟩

end GraphAlgorithms.Congestion.Network.Extractor

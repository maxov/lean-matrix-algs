import Algorithms.Graph.Congestion.EngineSubtract

/-! Read the active source, follow the forest to its root and inspect both balances. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

structure Ends (l : LayoutData V E) (eng : Engine V E) (x y : V) (s : State) : Prop where
  source : s.regs 53 = .inl (l.id x)
  target : s.regs 54 = .inl (l.id y)
  supply : s.regs 55 = .inr (eng.supply x)
  sink : s.regs 56 = .inr (eng.sink y)

omit [Fintype V] in
theorem Ends.keep (ends : Ends l eng x y s)
    (same : ∀ i : Fin 64, 53 ≤ i.val → i.val ≤ 56 → t.regs i = s.regs i) : Ends l eng x y t :=
  ⟨(same 53 (by decide) (by decide)).trans ends.source,
    (same 54 (by decide) (by decide)).trans ends.target,
    (same 55 (by decide) (by decide)).trans ends.supply,
    (same 56 (by decide) (by decide)).trans ends.sink⟩

def source : Code real 64 := .seq (Stack.peek 49 1 53) (.op (.copy 18 53))

theorem Ready.source (h : Ready G w b l eng idx s o) (active : eng.active = x::xs) :
    ∃ t, Exec w Extractor.source s t 3 ∧ Ready G w b l eng idx t o ∧
      t.regs 53 = .inl (l.id x) ∧ t.regs 18 = .inl (l.id x) ∧ t.mem = s.mem := by
  have stack := h.active
  have len := h.bound
  have work := h.space.work
  have fit := h.space.cuts.trans_lt h.space.fit
  rw [active] at stack len
  rw [List.length_cons] at len
  obtain ⟨u,e,ptr,_,fr⟩ := stack.peek (i := 53) (w := w) h.one (by decide) (by omega)
    (decide_eq_true (h.space.bound x))
  have addr : u.regs 53 = .inl (l.id x) := ptr
  have cp := exec_copy (dst := 18) addr (h.space.bound x)
  refine ⟨_,e.seq cp,h.regs fr.mem_eq ?_,?_,by simp [Data.set],fr.mem_eq⟩
  · intro i hi
    unfold stable reserved at hi
    simp [Data.set,show i ≠ 18 by omega,fr.reg i (by simp; omega)]
  simp [Data.set,addr]

def balances : Code real 64 :=
  .seq (.op (.copy 54 16)) <| .seq (loadAt 55 3 45 53) (loadAt 56 3 46 54)

theorem Ready.balances (h : Ready G w b l eng idx s o)
    (src : s.regs 53 = .inl (l.id x)) (dst : s.regs 16 = .inl (l.id y)) :
    ∃ t, Exec w Extractor.balances s t 5 ∧ Ready G w b l eng idx t o ∧
      Ends l eng x y t ∧ t.mem = s.mem := by
  have hi := h.space.pool.fit
  have order := h.space.order
  have first := h.space.first x
  have second := h.space.second y
  have cp := exec_copy (dst := 54) dst (h.space.bound y)
  let u := s.set 54 (.inl (l.id y))
  have load := exec_loadFieldAt (s := u) (dst := 55) (tmp := 3) (base := 45) (index := 53)
    (a := l.sources) (i := l.id x) (x := eng.supply x) h.fixed.supply src
    (show l.supply x < 2^w by omega) (h.supply x)
  let m := (u.set 3 (.inl (l.supply x))).set 55 (.inr (eng.supply x))
  have read := exec_loadFieldAt (s := m) (dst := 56) (tmp := 3) (base := 46) (index := 54)
    (a := l.sinks) (i := l.id y) (x := eng.sink y) h.fixed.sink (by simp [m,u,Data.set])
    (show l.sink y < 2^w by omega) (h.sink y)
  refine ⟨_,cp.seq (load.seq read),h.regs rfl ?_,⟨src,rfl,rfl,rfl⟩,rfl⟩
  intro i hi
  unfold stable reserved at hi
  simp [Data.set,m,u,show i ≠ 54 by omega,show i ≠ 55 by omega,show i ≠ 56 by omega,
    show i ≠ 3 by omega]

def survey : Code real 64 := .seq source (.seq rootQuery balances)

variable [Fintype E]

theorem Ready.survey (h : Ready G w b l eng idx s o)
    (forest : G.Forest f F) (ok : G.Indexed f F idx D) (active : eng.active = x::xs) :
    let res := seekRoot idx b (Fintype.card V) x
    ∃ t, ExecWithin w Extractor.survey s t (Machine.cost b res.2.2+8) ∧
      Ready G w b l eng res.1 t o ∧ Ends l eng x res.2.1 t ∧
      ∀ j ≥ l.start, t.mem j = s.mem j := by
  obtain ⟨u,e,cur,src,ptr,mem⟩ := h.source active
  obtain ⟨m,ex,live,root,keep,fr⟩ := cur.seek forest ok ptr
  obtain ⟨t,run,st,ends,last⟩ := live.balances ((keep 53 (by decide)).trans src) root
  exact ⟨t,(e.within.seq (ex.seq run.within)).mono (by omega),st,ends,
    fun j hj => (congrFun last j).trans ((fr j hj).trans (congrFun mem j))⟩

end GraphAlgorithms.Congestion.Network.Extractor

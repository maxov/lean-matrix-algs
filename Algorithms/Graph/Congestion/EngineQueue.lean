import Algorithms.Graph.Congestion.EngineLayout

/-! Represent each outgoing edge by its oriented endpoint and residual magnitude. The sign is needed only to prove the representation. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}

def label (G : Network V E) (l : LayoutData V E) (pool : Pool V E) (i : E) :=
  l.id (G.headAt pool.value i)

/-- Inactive slots need no endpoint information. In particular the
empty image is independent of the graph and of both numberings. -/
def tag (G : Network V E) (l : LayoutData V E) (pool : Pool V E) (i : E) :=
  if pool.value i = 0 then 0 else label G l pool i

def magnitude (pool : Pool V E) (i : E) := |pool.value i|

def Queues (G : Network V E) (l : LayoutData V E) (pool : Pool V E) (s : State) :=
  ∃ next, BucketTable.Holds s l.row l.slot (tag G l pool) (magnitude pool) pool.queues next

structure Top (G : Network V E) (l : LayoutData V E) (pool : Pool V E)
    (v : V) (i : E) (es : List E) (s : State) : Prop where
  nz : pool.value i ≠ 0
  head : pool.queues v = i::es
  row : s.regs 57 = .inl (l.row v)
  addr : s.regs 58 = .inl (BucketTable.valueAt l.slot i)
  tail : s.regs 59 = .inl (BucketTable.addressOf l.slot es.head?)
  key : s.regs 60 = .inl (label G l pool i)
  val : s.regs 61 = .inr (magnitude pool i)

theorem Top.keep (ok : Top G l pool v i es s)
    (same : ∀ n : Fin 64, 57 ≤ n.val → n.val ≤ 61 → t.regs n = s.regs n) :
    Top G l pool v i es t :=
  ⟨ok.nz,ok.head,(same 57 (by decide) (by decide)).trans ok.row,
    (same 58 (by decide) (by decide)).trans ok.addr,(same 59 (by decide) (by decide)).trans ok.tail,
    (same 60 (by decide) (by decide)).trans ok.key,(same 61 (by decide) (by decide)).trans ok.val⟩

def readQueue : Code real 64 :=
  .seq (.op (.alu .wordAdd 57 ![47,54])) (BucketTable.fetch 57 1 58 59 60 61)

variable [Fintype V]

theorem Queues.keep (ok : Queues G l pool s) (space : Space w b l)
    (mem : ∀ j, l.buckets ≤ j → j < l.stack → t.mem j = s.mem j) : Queues G l pool t :=
  let ⟨n,h⟩ := ok
  ⟨n,h.keep space.pool mem⟩

theorem Queues.read (ok : Queues G l pool s) (space : Space w b l)
    (nz : pool.value i ≠ 0) (hd : pool.queues v = i::es) (base : s.regs 47 = .inl l.buckets)
    (src : s.regs 54 = .inl (l.id v)) (one : s.regs 1 = .inl 1) :
    ∃ t, Exec w readQueue s t 7 ∧ Top G l pool v i es t ∧ t.mem = s.mem ∧
      ∀ n : Fin 64, n.val < 57 ∨ 61 < n.val → t.regs n = s.regs n := by
  obtain ⟨next,h⟩ := ok
  have bound := (space.pool.rows v).2.trans space.pool.fit
  have add := exec_wordAdd (dst := 57) base src bound
  let m := s.set 57 (.inl (l.row v))
  have old := h.keep (t := m) space.pool (fun _ _ _ => rfl)
  obtain ⟨t,run,addr,tail,key,val,fr⟩ :=
    old.fetch (ptr := 57) (one := 1) (value := 58) (link := 59) (tag := 60) (cost := 61)
      space.pool hd rfl one (by decide) (by rw [tag,ite_eq_right nz]; exact space.bound _)
  rw [h.linked.read hd] at tail
  rw [tag,ite_eq_right nz] at key
  refine ⟨t,add.seq run,⟨nz,hd,fr.reg 57 (by decide),addr,tail,key,val⟩,fr.mem_eq,?_⟩
  intro n hn
  rw [fr.reg n (by simp; omega)]
  simp [m,Data.set,show n ≠ 57 by omega]

variable [DecidableEq V]

theorem Queues.pop (ok : Queues G l pool s) (space : Space w b l)
    (top : Top G l pool v i es s) :
    ∃ t, Exec (M := real) w (.op (.store 57 59)) s t 1 ∧ Queues G l (pool.remove v) t ∧
      RAMLib.Frame (M := real) ∅ {l.row v} s t := by
  obtain ⟨next,h⟩ := ok
  have tail := top.tail
  rw [← h.linked.read top.head] at tail
  obtain ⟨t,run,new,fr⟩ := h.pop space.pool top.head top.row tail
  exact ⟨t,run,⟨next,new⟩,fr⟩

end GraphAlgorithms.Congestion.Network.Extractor

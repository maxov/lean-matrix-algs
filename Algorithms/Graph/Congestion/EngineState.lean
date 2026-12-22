import Algorithms.Graph.Congestion.EngineCancel

/-! Keep the weighted forest, outgoing edges, supply stack, and two balance arrays live between operations. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]

abbrev ForestState (w b : ℕ) (l : LayoutData V E) (idx : Index V) (s : State) :=
  Machine.Stored w b l.tree l.forest idx.up idx.paths (core s)

structure Ready (G : Network V E) (w b : ℕ) (l : LayoutData V E) (eng : Engine V E)
    (idx : Index V) (s : State) (o : ℕ) : Prop where
  space : Space w b l
  forest : ForestState w b l idx s
  fixed : Fixed l s
  supply : Column s l.supply Sum.inr eng.supply
  sink : Column s l.sink Sum.inr eng.sink
  queues : Queues G l eng.pool s
  active : Stack.Holds (Machine.leaf l.tree) s 49 l.stack eng.active
  bound : l.stack+eng.active.length ≤ l.scratch
  output : s.regs 50 = .inl o
  low : l.output ≤ o

def reserved (i : Fin 64) := i.val ≤ 2 ∨ i = 12 ∨ i = 20 ∨ i = 22 ∨ i = 24
def stable (i : Fin 64) := reserved i ∨ (45 ≤ i.val ∧ i.val ≤ 52) ∨ i = 62

omit [Fintype V] in
theorem external (h : ForestState w b l idx s)
    (mem : ∀ j < l.start, t.mem j = s.mem j)
    (regs : ∀ i, reserved i → t.regs i = s.regs i) :
    ForestState w b l idx t := by
  apply Machine.Stored.external (z := bank s) (u := bank t) h mem
  intro i hi
  apply regs (inner i)
  simp only [reserved,inner,RAMLib.Registers.initial,Function.Embedding.coeFn_mk,
    Fin.val_castLE,Fin.ext_iff] at *
  omega

theorem Ready.zero (h : Ready G w b l eng idx s o) : s.regs 0 = .inl 0 :=
  Machine.Stored.zero (z := bank s) h.forest

theorem Ready.one (h : Ready G w b l eng idx s o) : s.regs 1 = .inl 1 :=
  Machine.Stored.one (z := bank s) h.forest

theorem Ready.frame {idx' : Index V} (h : Ready G w b l eng idx s o)
    (forest : ForestState w b l idx' t)
    (regs : ∀ i : Fin 64, (45 ≤ i.val ∧ i.val ≤ 52) ∨ i = 62 → t.regs i = s.regs i)
    (mem : ∀ j, l.start ≤ j → j < l.scratch → t.mem j = s.mem j) :
    Ready G w b l eng idx' t o := by
  have space := h.space
  have order := space.order
  have bound := h.bound
  refine ⟨space,forest,h.fixed.keep (fun i hi => regs i (by omega)),h.supply.keep ?_,
    h.sink.keep ?_,h.queues.keep space ?_,h.active.keep (regs 49 (by decide)) ?_,h.bound,
    (regs 50 (by decide)).trans h.output,h.low⟩
  · intro x
    have := space.first_range x
    exact mem _ (by omega) (by omega)
  · intro x
    have := space.second_range x
    exact mem _ (by omega) (by omega)
  all_goals exact fun j lo hi => mem _ (by omega) (by omega)

theorem Ready.regs (h : Ready G w b l eng idx s o)
    (mem : t.mem = s.mem) (regs : ∀ i, stable i → t.regs i = s.regs i) :
    Ready G w b l eng idx t o :=
  h.frame (external h.forest (fun j _ => congrFun mem j) (fun i hi => regs i (.inl hi)))
    (fun i hi => regs i (.inr hi)) (fun j _ _ => congrFun mem j)

theorem Ready.replacePool (h : Ready G w b l eng idx s o)
    (new : Queues G l pool t) (regs : ∀ i, stable i → t.regs i = s.regs i)
    (mem : ∀ j, j < l.buckets ∨ l.stack ≤ j → t.mem j = s.mem j) :
    Ready G w b l {eng with pool := pool} idx t o := by
  have order := h.space.order
  refine ⟨h.space,external h.forest (fun j hj => mem j (by omega)) (fun i hi => regs i (.inl hi)),
    h.fixed.keep (fun i hi => regs i (.inr (by omega))),h.supply.keep ?_,
    h.sink.keep (fun v => mem _ (.inl (h.space.second v))),new,
    h.active.keep (regs 49 (.inr (by decide))) (fun j lo _ => mem j (.inr lo)),h.bound,
    (regs 50 (.inr (by decide))).trans h.output,h.low⟩
  intro x
  have := h.space.first x
  exact mem _ (.inl (by omega))

end GraphAlgorithms.Congestion.Network.Extractor

import Algorithms.Structures.Traversal.BucketRead
import Algorithms.Graph.Congestion.Theory.FastExtract
import Algorithms.Graph.DynamicForest.PathAssign
import Algorithms.Graph.DynamicForest.PathSubtract

/-! Persistent arrays and scratch space for indexed flow extraction. Forest calls borrow the first 45 registers. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
abbrev State := Data real 64
abbrev inner := RAMLib.Registers.initial (by decide : 45 ≤ 64)
abbrev bank (s : State) := RAMLib.Registers.view inner s
abbrev call (c : Code real 45) := RAMLib.Registers.rename inner c
abbrev core (s : State) := Machine.core (bank s)

variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}

structure LayoutData (V E : Type) where
  tree : Layout V
  forest : ℕ
  sources : ℕ
  sinks : ℕ
  buckets : ℕ
  slot : E → ℕ
  stack : ℕ
  scratch : ℕ
  answer : ℕ
  output : ℕ

namespace LayoutData

def id (l : LayoutData V E) (x : V) := l.tree.addr 0 x
def supply (l : LayoutData V E) (x : V) := l.sources + l.id x
def sink (l : LayoutData V E) (x : V) := l.sinks + l.id x
def row (l : LayoutData V E) (x : V) := l.buckets + l.id x
def start (l : LayoutData V E) := PathStore.endLinks l.tree l.forest

theorem inj (l : LayoutData V E) : Function.Injective l.id :=
  fun _ _ eq => (l.tree.unique eq).2

theorem supply_inj (l : LayoutData V E) : Function.Injective l.supply :=
  fun _ _ h => l.inj (Nat.add_left_cancel h)

theorem sink_inj (l : LayoutData V E) : Function.Injective l.sink :=
  fun _ _ h => l.inj (Nat.add_left_cancel h)

end LayoutData

structure Space [Fintype V] (w b : ℕ) (l : LayoutData V E) : Prop where
  size : Fintype.card V < 2^b
  order : l.start ≤ l.sources ∧ l.sources ≤ l.sinks ∧ l.sinks ≤ l.buckets ∧ l.buckets ≤ l.stack
  first : ∀ x, l.supply x < l.sinks
  second : ∀ x, l.sink x < l.buckets
  pool : BucketTable.Space w l.buckets l.stack l.row l.slot
  active : l.stack + Fintype.card V ≤ l.scratch
  work : l.scratch+1+Fintype.card V ≤ l.answer
  cuts : l.answer+1+Fintype.card V ≤ l.output
  fit : l.output < 2^w

variable [Fintype V] {l : LayoutData V E}

theorem Space.bound (space : Space w b l) (x : V) : l.id x < 2^w :=
  (Nat.le_add_left _ _).trans_lt ((space.pool.rows x).2.trans space.pool.fit)

theorem Space.first_range (space : Space w b l) (x : V) :
    l.start ≤ l.supply x ∧ l.supply x < l.sinks :=
  ⟨space.order.1.trans (Nat.le_add_right ..),space.first x⟩

theorem Space.second_range (space : Space w b l) (x : V) :
    l.sinks ≤ l.sink x ∧ l.sink x < l.buckets := ⟨Nat.le_add_right ..,space.second x⟩

structure Fixed (l : LayoutData V E) (s : State) : Prop where
  supply : s.regs 45 = .inl l.sources
  sink : s.regs 46 = .inl l.sinks
  buckets : s.regs 47 = .inl l.buckets
  stack : s.regs 48 = .inl l.stack
  scratch : s.regs 51 = .inl l.scratch
  answer : s.regs 52 = .inl l.answer
  zero : s.regs 62 = .inr 0

omit [Fintype V] in
theorem Fixed.keep (ok : Fixed l s)
    (same : ∀ i : Fin 64, 45 ≤ i.val ∧ i.val ≤ 48 ∨ i = 51 ∨ i = 52 ∨ i = 62 →
      t.regs i = s.regs i) : Fixed l t :=
  ⟨(same 45 (by decide)).trans ok.supply,(same 46 (by decide)).trans ok.sink,
    (same 47 (by decide)).trans ok.buckets,(same 48 (by decide)).trans ok.stack,
    (same 51 (by decide)).trans ok.scratch,(same 52 (by decide)).trans ok.answer,
    (same 62 (by decide)).trans ok.zero⟩

end GraphAlgorithms.Congestion.Network.Extractor

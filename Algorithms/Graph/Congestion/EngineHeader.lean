import Algorithms.Machine.Record.Header
import Algorithms.Graph.Congestion.EngineImage

/-! A fixed-size header after the input arrays. The machine restores the first leaf before making any forest call. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]
variable [Fintype E] {bals targets : V → ℝ}
variable {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
variable [DecidableEq V]

abbrev Full := Data real 65
abbrev low := RAMLib.Registers.initial (by decide : 64 ≤ 65)
abbrev part (z : Full) := RAMLib.Registers.view low z

def args (l : LayoutData V E) (b n : ℕ) : List (ℕ ⊕ ℝ) :=
  [.inl (2*l.tree.size),.inl (l.tree.buffer b),.inl l.tree.start,.inl l.forest,
   .inl l.sources,.inl l.sinks,.inl l.buckets,.inl l.stack,.inl (l.stack+n),
   .inl l.output,.inl l.scratch,.inl l.answer,.inl (l.output-1)]

def entry (G : Network V E) (l : LayoutData V E) (b : ℕ)
    (bals targets : V → ℝ) (f : E → ℝ) : Cslib.GenericRAM.State real 65 :=
  Header.entry 65 (image G l bals targets f) l.scratch (args l b (live bals).card) []

def loadInput : Code real 65 :=
  .seq (Header.load 0 1 44 6 [2,12,20,24,45,46,47,48,49,50,51,52,64]) <|
  .seq (.op (.copy 22 12)) (.op (.const 62 (.rational 0)))

omit [Fintype E] [DecidableEq V] in
theorem Space.start (space : Space w b l) :
    l.start ≤ l.scratch ∧ 0 < l.start ∧ l.forest < l.start ∧ 2*l.tree.size < l.start := by
  have := space.order
  have := space.active
  have := l.tree.positive
  unfold LayoutData.start PathStore.endLinks at *
  omega

theorem header_valid (G : Network V E) (bals targets : V → ℝ) (f : E → ℝ)
    (space : Space w b l) (eq : l.forest = PathNode.limit l.tree b) :
    RAMLib.Algebraic.Record.Valid w
      (image G l bals targets f 0 :: args l b (live bals).card) := by
  have pos := space.start
  have tree := l.tree.positive
  have ord := space.order
  have bound := space.active
  have cap := space.work
  have endAt := space.cuts.trans_lt space.fit
  have size := Finset.card_le_univ (live bals)
  have buf : l.tree.buffer b ≤ l.forest := eq.symm ▸ Nat.le_add_right ..
  have base : l.tree.start ≤ l.tree.buffer b := Nat.le_add_right ..
  have first : image G l bals targets f 0 = .inr 0 := by
    rw [image,ite_eq_left pos.2.1,PathStore.memory,ite_eq_left tree]
    simp [PathStore.leafData]
  have := space.fit
  rw [first]
  simp [RAMLib.Algebraic.Record.Valid,args,admissible]
  omega

end GraphAlgorithms.Congestion.Network.Extractor

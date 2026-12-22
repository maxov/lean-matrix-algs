import Algorithms.Graph.Congestion.EngineEmptyQueue

/-! The zero-flow forest depends only on the dimensions. All paths
are singletons, both balance columns are zero and the stack is empty. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E}
    {l : LayoutData V E} {b w p q n : ℕ} {f : E → ℝ} {bals targets : V → ℝ}
    {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
    {mem : ℕ → ℕ ⊕ ℝ}
local notation "B" => pathWidth V
local notation "W" => width V E
local notation "L" => layout (pathWidth V) vertices edges

def leafCell (i : ℕ) : ℕ ⊕ ℝ :=
  if i%6 = 0 then .inr 0 else if i%6 = 1 then .inr 0 else if i%6 = 2 then .inl 1 else .inl 0

def emptyCell (l : LayoutData V E) (i : ℕ) : ℕ ⊕ ℝ :=
  if i < l.tree.start then leafCell i
  else if i < l.start then .inl 0
  else if i < l.buckets then .inr 0
  else if i < l.stack ∧ l.nodes ≤ i ∧ (i-l.nodes)%3 = 2 then .inr 0
  else .inl 0

theorem empty_image (G : Network V E) (i : ℕ) :
    image G L 0 0 0 i = emptyCell L i := by
  have sp := space vertices edges
  have ord := sp.order
  have small : (L).tree.start ≤ (L).start := by
    simp only [layout,LayoutData.start,PathStore.endLinks,PathNode.limit,PathLookup.Layout.buffer]
    omega
  rw [image,emptyCell]
  by_cases lo : i < (L).start
  · rw [ite_eq_left lo,PathStore.memory]
    by_cases leaf : i < (L).tree.start
    · rw [ite_eq_left leaf,ite_eq_left leaf]
      simp [leafCell,PathStore.leafData,Function.extend_def]
    rw [ite_eq_right leaf,ite_eq_right leaf,ite_eq_left lo]
    simp [Function.extend_def,PathStore.ref]
  rw [ite_eq_right lo,ite_eq_right (by omega : ¬i < (L).tree.start),ite_eq_right lo]
  by_cases sinks : i < (L).sinks
  · rw [ite_eq_left sinks,ite_eq_left (by omega : i < (L).buckets)]
    simp [Function.extend_def]
  rw [ite_eq_right sinks]
  by_cases buckets : i < (L).buckets
  · simp [buckets,Function.extend_def]
  rw [ite_eq_right buckets,ite_eq_right buckets]
  by_cases stack : i < (L).stack
  · simpa only [stack,ite_true,true_and] using empty_queue G stack
  have nil : balanceStack (0 : V → ℝ) = [] := by
    rw [← List.length_eq_zero_iff,balanceStack_length]
    simp [live]
  simp [stack,nil,Stack.image]

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem empty_valid {i : ℕ} (pos : 1 < 2^w) : admissible w (emptyCell l i) = true := by
  unfold emptyCell leafCell
  split_ifs <;> simp [admissible,pos]

end GraphAlgorithms.Congestion.Network.Extractor

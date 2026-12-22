import Algorithms.Graph.Congestion.EnginePatterns

/-! The runs fill exactly the protected interval including the first
header word. The payload and shipment output can follow immediately. -/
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

open RAMLib.Algebraic.Record
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E

omit [DecidableEq V] in
theorem intervals :
    (L).tree.start = 6*(B*N)+1 ∧ (L).tree.start ≤ (L).start ∧
      (L).start ≤ (L).buckets ∧ (L).buckets ≤ (L).nodes ∧
      (L).stack = (L).nodes+3*M ∧ (L).scratch = (L).stack+N := by
  have ord := (space vertices edges).order
  refine ⟨rfl,?_,by omega,Nat.le_add_right ..,rfl,rfl⟩
  simp only [layout,LayoutData.start,PathStore.endLinks,PathNode.limit,PathLookup.Layout.buffer]
  omega

omit [DecidableEq V] in
theorem initial_length : (initialCells L B).length = (L).scratch := by
  have h := intervals (vertices := vertices) (edges := edges)
  simp only [initialCells,List.length_cons,List.length_append,copies_length,
    List.length_nil,leafPattern,edgePattern]
  omega

theorem initial_read (G : Network V E) (data : OutputsSlice mem q (initialCells L B))
    {i : ℕ} (lo : 0 < i) (hi : i < (L).scratch) :
    mem (q+i) = image G L 0 0 0 i := by
  have h := intervals (vertices := vertices) (edges := edges)
  rw [empty_image,emptyCell]
  simp only [initialCells,List.append_assoc,outputsSlice_cons] at data
  obtain ⟨leaf,t⟩ := splitCells data.2
  rw [copies_length,show leafPattern.length = 6 from rfl,
    show q+1+B*N*6 = q+(L).tree.start by omega] at t
  split
  · exact leaf_at leaf lo (by omega)
  obtain ⟨words,t⟩ := splitCells t
  simp only [copies_length,List.length_singleton,Nat.mul_one] at t
  rw [show q+(L).tree.start+((L).start-(L).tree.start) = q+(L).start by omega] at t
  split
  · exact constant_at words (by omega) (by omega)
  obtain ⟨balances,t⟩ := splitCells t
  simp only [copies_length,List.length_singleton,Nat.mul_one] at t
  rw [show q+(L).start+((L).buckets-(L).start) = q+(L).buckets by omega] at t
  split
  · exact constant_at balances (by omega) (by omega)
  obtain ⟨dir,t⟩ := splitCells t
  by_cases node : i < (L).nodes
  · rw [ite_eq_right (fun h => node.not_ge h.2.1)]
    exact constant_at dir (by omega) (by omega)
  simp only [copies_length,List.length_singleton,Nat.mul_one] at t
  rw [show q+(L).buckets+((L).nodes-(L).buckets) = q+(L).nodes by omega] at t
  obtain ⟨slots,t⟩ := splitCells t
  by_cases stack : i < (L).stack
  · simp only [stack,not_lt.mp node,true_and]
    exact edge_at slots (by omega) (by omega)
  rw [ite_eq_right (fun h => stack h.1)]
  rw [copies_length,show edgePattern.length = 3 from rfl,
    show q+(L).nodes+M*3 = q+(L).stack by omega] at t
  exact constant_at t (by omega) (by omega)

theorem initialized (G : Network V E) (data : OutputsSlice mem q (initialCells L B))
    (room : q+(L).scratch < 2^w) : EmptyForest G L q w mem := by
  have ptr := (outputsSlice_cons.mp data).1
  refine ⟨ptr,fun _ lo hi => initial_read G data lo hi,?_⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with z|pos
  · rw [z,Nat.add_zero,ptr]
    exact decide_eq_true (by omega)
  rw [initial_read G data pos hi,empty_image]
  exact empty_valid (by omega)

end GraphAlgorithms.Congestion.Network.Extractor

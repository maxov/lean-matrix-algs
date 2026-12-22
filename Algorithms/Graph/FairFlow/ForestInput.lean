import Algorithms.Machine.Record.Index
import Algorithms.Machine.Traversal.StackInput
import Algorithms.Matrix.Workspace.BlockInput
import Algorithms.Graph.FairFlow.ForestLayout

/-! An empty directory, the vertex stack, the restart records and both orientations of each edge. The input supplies no traversal order or links. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}

namespace ForestScan
open RAMLib.Algebraic RAMLib.Sequence Indexed.Transfers
variable [DecidableEq E]

def starts (V : Type) [Fintype V] (a : ℕ) : Cells :=
  (stackOrder V).reverse.map (Sum.inl ∘ root a)

def rootRow (v : V) : Cells := [.inl 1,.inl 0,.inl (loc v),.inl 0,.inl 0,.inr 0]

def blanks (V : Type) [Fintype V] := (stackOrder V).reverse.flatMap rootRow

def page (G : Network V E) (a j : ℕ) : Cells :=
  if j = 9 then List.replicate (Fintype.card V) (.inl 1)
  else if j = 10 then starts V a
  else if j = 11 then blanks V
  else if 14 ≤ j then chunk a (arcs G a) (j-14) else []

structure Raw (G : Network V E) (a : ℕ) (mem : ℕ → Cell) : Prop where
  vertices : 8*Fintype.card V < a
  edges : 8*Fintype.card E < a
  heads : ∀ v : V, mem (dir a v) = .inl 1
  stack : OutputsSlice mem (base a 10) (starts V a)
  rows : OutputsSlice mem (base a 11) (blanks V)
  data : OutputsSlice mem (base a 14) (arcs G a)

omit [DecidableEq V] [DecidableEq E] in
theorem sizes (V : Type) [Fintype V] (a : ℕ) :
    (starts V a).length = Fintype.card V ∧ (blanks V).length = Fintype.card V*6 := by
  rw [starts,List.length_map,List.length_reverse,stackOrder_length,blanks,
    Record.cells_length _ (n := 6) (fun _ => rfl),List.length_reverse,stackOrder_length]
  exact ⟨rfl,rfl⟩

omit [DecidableEq V] [DecidableEq E] in
theorem Raw.keep {mem other : ℕ → Cell} (h : Raw G a mem)
    (eq : ∀ j, base a 9 ≤ j → j < base a 16 → other j = mem j) : Raw G a other := by
  have n := h.vertices
  have m := h.edges
  refine ⟨n,m,fun v => (eq _ (Nat.le_add_right ..) ?_).trans (h.heads v),
    Record.keepSlice h.stack ?_,Record.keepSlice h.rows ?_,Record.keepSlice h.data ?_⟩
  · have : loc v < Fintype.card V := (Fintype.equivFin V v).isLt
    change 64+9*a+loc v < 64+16*a
    omega
  all_goals
    intro j lo hi
    first | rw [(sizes V a).1] at hi | rw [(sizes V a).2] at hi | rw [arcs_length] at hi
    apply eq <;> norm_num [base] at lo hi ⊢ <;> omega

omit [DecidableEq V] [DecidableEq E] in
theorem page_valid (h : Room G w a) (j : ℕ) : Record.Valid w (page G a j) := by
  unfold page
  split
  · intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact decide_eq_true h.space.one
  split
  · intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
    have := h.vertices
    have := h.fit
    have : loc v < Fintype.card V := (Fintype.equivFin V v).isLt
    exact decide_eq_true (show 64+11*a+loc v*6 < 2^w by omega)
  split
  · intro x hx
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hx
    have idx : loc v < 2^w := (Nat.le_add_left _ _).trans_lt
      ((h.space.rows v).2.trans_le h.space.mid_hi |>.trans h.space.bound)
    have bound : w ≠ 0 := by have := h.fit; rintro rfl; simp at this
    simp [rootRow] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> simp [admissible,bound,idx]
  split
  · apply chunk_valid
    intro x hx
    obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp hx
    exact h.space.entry _ v x hv
  simp [Record.Valid]

omit [DecidableEq V] [DecidableEq E] in
theorem raw_loaded {data : ℕ → Cells} (h : Room G w a)
    (stored : OutputsSlice s.mem 64 (pages a 16 data))
    (eq : ∀ j, 9 ≤ j → j < 16 → data j = page G a j) : Raw G a s.mem := by
  have n := h.vertices
  have m := h.edges
  have atPage (i : Page) (lo : 9 ≤ i.val) (hi : i.val < 16)
      (size : (page G a i.val).length < a) : Packed a s i (page G a i.val) := by
    rw [← eq _ lo hi] at size ⊢
    exact of_pages stored hi size
  refine ⟨n,m,?_,(atPage 10 (by decide) (by decide) ?_).data,
    (atPage 11 (by decide) (by decide) ?_).data,?_⟩
  · intro v
    have d : OutputsSlice s.mem (base a 9) (List.replicate (Fintype.card V) (.inl 1)) :=
      (atPage 9 (by decide) (by decide) (by simp [page]; omega)).data
    have cell := d (loc v) (by rw [List.length_replicate]; exact (Fintype.equivFin V v).isLt)
    rw [List.getElem_replicate] at cell
    exact cell
  · change (starts V a).length < a
    rw [(sizes V a).1]; omega
  · change (blanks V).length < a
    rw [(sizes V a).2]; omega
  apply block_input (i := 14) stored _ (by omega)
  · rw [arcs_length]; change 14*a+14*Fintype.card E ≤ 16*a; omega
  intro j lo hi
  change 14 ≤ j at lo
  rw [eq j (by omega) hi,page]
  split_ifs <;> first | rfl | omega

end ForestScan
end GraphAlgorithms.Congestion.Network.Balance

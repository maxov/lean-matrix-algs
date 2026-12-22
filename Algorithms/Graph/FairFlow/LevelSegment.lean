import Algorithms.Graph.FairFlow.SolverSegment
import Algorithms.Graph.FairFlow.Theory.LevelDimensions
import Algorithms.Graph.FairFlow.LevelOrder
import Algorithms.Graph.FairFlow.Header
import Algorithms.Graph.FairFlow.OwnerSpace

/-! Compute the solver stride from three counts. A complete level
has exactly one membership per vertex, even when some rows are empty. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.LevelOrder
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic Balance
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Network V E} {ps : List (V → V)} {u v : V}
    {B T L M r p w : ℕ} {δ c : ℝ} {s : Data real r}
def pitch (n m k : ℕ) := stride (records n m k)

def header (n m k T L M : ℕ) (δ c : ℝ) :=
  List.ofFn (registers (pitch n m k) (solverHeader n m (k*n) k (k*n) (records n m k) T L M δ c))

local notation "n" => Fintype.card V
local notation "m" => Fintype.card E

theorem header_valid (G : Network V E) (ps : List (V → V)) (u : V)
    (len : 0 < ps.length) (room : 64+32*pitch n m ps.length < 2^w)
    (T L M : ℕ) (δ c : ℝ) :
    Record.Valid w (header n m ps.length T L M δ c) := by
  have dim := dimensions G ps (Fintype.card_pos_iff.mpr ⟨u⟩) len
  have ok := layoutArgs_valid dim room (dim.owner_space u (layers ps) (Fintype.card_prod ..))
    T L M δ c
  rw [layout_header,entries,Fintype.card_prod,Fintype.card_fin] at ok
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact register_valid room ok j

structure PackedLevels (G : Network V E) (ps : List (V → V)) (u v : V)
    (T L M : ℕ) (δ c : ℝ) (p : ℕ) (mem : ℕ → Cell) : Prop where
  args : OutputsSlice mem (p+24) (header n m ps.length T L M δ c)
  pair : OutputsSlice mem (Segment.page p (pitch n m ps.length) 0) (keys (terminals u v))
  owners : OutputsSlice mem (Segment.page p (pitch n m ps.length) 1) (ownerCells _ u (layers ps))
  graph : OutputsSlice mem (Segment.page p (pitch n m ps.length) 2) G.indexed.cells

theorem PackedLevels.input {mem : ℕ → Cell} (h : PackedLevels G ps u v T L M δ c p mem) :
    SegmentInput G (tests ps) (layers ps) u v (records n m ps.length) T L M δ c p mem := by
  refine ⟨?_,h.pair,h.owners,h.graph⟩
  rw [layout_header,entries,Fintype.card_prod,Fintype.card_fin]
  exact h.args

theorem packed_run [DecidableEq E] (f : Fin 6 ↪ Fin r) (len : 0 < ps.length) (depth : ps.length ≤ B+2)
    (ne : u ≠ v) (hd : 0 < δ) (h : PackedLevels G ps u v T L M δ c p s.mem)
    (room : p+Segment.space (pitch n m ps.length) ≤ 2^w)
    (ptr : s.regs (f 0) = .inl p) (data : s.regs (f 1) = .inl (p+88)) :
    let z := G.fairSolve (tests ps) u v T L M δ
    let a := pitch n m ps.length
    let cost := G.buildCost (tests ps) B + G.fairCost (tests ps) T L M
    ∃ t, ExecWithin w (segmentProgram f) s t (10*cost) ∧
      t.mem (p+24+59) = .inr (if G.accepts u v c z.1 z.2 then 1 else 0) ∧
      OutputsSlice t.mem (Segment.page p a 17) (fields (COO.flatten (indicator z.1))) ∧
      OutputsSlice t.mem (Segment.page p a 19) (fields (COO.flatten z.2)) ∧
      (∀ j, j < p ∨ p+Segment.space a ≤ j → t.mem j = s.mem j) ∧
      ∀ i, (∀ j, f j ≠ i) → t.regs i = s.regs i := by
  have dim := dimensions G ps (Fintype.card_pos_iff.mpr ⟨u⟩) len
  exact segment_spec f dim (by rwa [Fintype.card_fin]) ne hd
    (dim.owner_space u _ (Fintype.card_prod ..)) h.input room ptr data

end GraphAlgorithms.Congestion.Network.LevelOrder

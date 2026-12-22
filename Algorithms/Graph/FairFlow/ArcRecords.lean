import Algorithms.Graph.FairFlow.FillOwners
import Algorithms.Matrix.Sparse.FromRecords

/-! Interleaved local edge records can start at the solver base.
They are consumed before writing any headers or owner rows. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] {G : Network V E}
    {w p q r a : ℕ} {s : D} {ps : List (V → V)} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
open Workspace
variable {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
local notation "m" => arcCount G U c nn
local notation "size" => rowPitch U.card m ps.length

def recordCells (U : Finset V) := COO.Stream.entry (address U) (address U)

def arcRecords (G : Network V E) (U : Finset V) (c : Option Bool → V → ℝ) :=
  (ordinary G U ++ stars U c).flatMap (recordCells U)

theorem arc_length (nn : ∀ i v, v ∈ U → 0 ≤ c i v) :
    (ordinary G U ++ stars U c).length = arcCount G U c nn := by
  have := arcCells_length (G := G) nn
  rw [arcCells,COO.numbered_length] at this
  omega

theorem records_length (nn : ∀ i v, v ∈ U → 0 ≤ c i v) :
    (arcRecords G U c).length = 3*arcCount G U c nn := by
  rw [arcRecords,Algebraic.Record.cells_length (recordCells U) (n := 3) (fun _ => rfl),
    arc_length nn,Nat.mul_comm]

theorem address_lt (i : V ⊕ Option Bool) : address U i < U.card+3 := by
  rcases i with v|j
  · change localIndex U v < _
    by_cases hv : v ∈ U
    · have := localIndex_lt hv
      omega
    rw [localIndex,dite_eq_right hv]
    omega
  change U.card+(hubIndex j).val < _
  omega

theorem packArcs (input : OutputsSlice s.mem p (arcRecords G U c)) (head : Bounds s m)
    (src : s.regs 3 = .inl p) (dst : s.regs 4 = .inl (Segment.page p size 2))
    (room : p+Segment.space size ≤ 2^w) :
    ∃ t, ExecWithin w COO.Stream.fromRecords s t (21*m+21) ∧
      OutputsSlice t.mem (Segment.page p size 2) (arcCells G U c) ∧
      Outside s t (Segment.page p size 2) (3*m+3) := by
  have len := arc_length (G := G) nn
  have bound := Segment.fit size
  rw [Segment.space] at room
  have vert : U.card+3 ≤ size := (Nat.le_mul_of_pos_left _ (Nat.succ_pos ps.length)).trans
    (pitch_bounds _ m _).1
  have edge := (pitch_bounds U.card m ps.length).2.2
  have page : Segment.page p size 2 = p+152+2*size := by
    norm_num [Segment.page,base,← Nat.add_assoc]
  have small (i : V ⊕ Option Bool) : address U i < 2^w := (address_lt i).trans (by omega)
  obtain ⟨t,go,out,_,fr⟩ := COO.Stream.fromRecords_spec (xs := ordinary G U ++ stars U c)
    (row := address U) (col := address U) (by rw [len]; exact head) src dst
    (fun _ _ => small _) (fun _ _ => small _) (by omega) (by omega) (by omega) input
  rw [len] at go fr
  exact ⟨t,go,out,fr⟩

end GraphAlgorithms.Congestion.Network.Regional

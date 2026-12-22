import Algorithms.Graph.FairFlow.RegionalStream
import Algorithms.Matrix.Indexed.Stable
import Algorithms.Machine.Memory.Protected
import Algorithms.Matrix.Sparse.EmitLive

/-! The sentinel is the global vertex count, so the same lookup
table works across subregions of different sizes. Only the source
incidence can contribute an ordinary edge record. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def lookupKey (U : Finset V) (v : V) := if v ∈ U then localIndex U v else N

theorem lookup_le (U : Finset V) (v : V) : lookupKey U v ≤ N := by
  unfold lookupKey
  split
  next h => exact (localIndex_lt h).le.trans (card_le_univ _)
  exact le_rfl

def edgeRecord (G : Network V E) (U : Finset V) : E ⊕ E → Cells
  | .inl i => COO.Stream.liveEntry N (localIndex U (G.src i)) (lookupKey U (G.dst i)) (G.cap i)
  | .inr _ => []

def rowRecords (G : Network V E) (order : Fin m ≃ E) (U : Finset V) (v : V) :=
  (Incidences.lists G order v).flatMap (edgeRecord G U)

variable [Fintype E]
local notation "ord" => Equiv.symm (Fintype.equivFin E)

theorem ordinary_records :
    (ordinary G U).flatMap (recordCells U) = (vertexOrder U).flatMap (rowRecords G ord U) := by
  rw [ordinary,ordinaryKeys,outgoing,sourceScan,region_list]
  unfold rowRecords
  rw [← List.flatMap_assoc]
  generalize List.flatMap _ (vertexOrder U) = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases i with
    | inr i => simpa [Sum.getLeft?,edgeRecord] using ih
    | inl i =>
      by_cases hv : G.dst i ∈ U
      · have lt : localIndex U (G.dst i) < N := (localIndex_lt hv).trans_le (card_le_univ _)
        by_cases z : G.cap i = 0 <;>
          simp [Sum.getLeft?,edgeRecord,COO.Stream.liveEntry,lookupKey,hv,lt,z,internal,
            recordCells,COO.Stream.entry,address,← ih]
      simp [Sum.getLeft?,edgeRecord,COO.Stream.liveEntry,lookupKey,hv,← ih]

end GraphAlgorithms.Congestion.Network.Regional

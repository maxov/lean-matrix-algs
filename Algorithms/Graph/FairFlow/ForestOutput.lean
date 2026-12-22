import Algorithms.Graph.FairFlow.ForestOrder
import Algorithms.Graph.FairFlow.ReserveForest
import Algorithms.Graph.FairFlow.LayerWriter
import Algorithms.Matrix.Sparse.FromAddresses

/-! After rollback the journal can hold the decoded triples. The
forest and the destination use the same regional vertex order. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Traversal Extractor Finset RAMLib.Sequence
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {A : Finset V} {p q dst w b n : ℕ} {s : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "B" => pathWidth V
local notation "W₀" => Extractor.width V E
local notation "L₀" => initialLayout V E
local notation "L₁" => forestLayout G A
variable {xs : List (Shipment V)}
local notation "base" => leafBase N B

theorem forest_shipments (h : LocalTransfers A xs) :
    Extractor.shipments L₁ xs = xs.flatMap
      (COO.Stream.entry (COO.Stream.encoded base 2 (localIndex A))
        (COO.Stream.encoded base 2 (localIndex A))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have inside := h x (by simp)
    have rest := ih (fun t ht => h t (by simp [ht]))
    unfold Extractor.shipments at *
    rw [List.flatMap_cons,List.flatMap_cons,rest,Extractor.cells,forest_id G A _ inside.1,
      forest_id G A _ inside.2]
    rfl

def readForest (V E : Type) [Fintype V] [Fintype E] (p dst : ℕ) : Block :=
  COO.Stream.fromAddresses (p+65+((initialLayout V E).output-1))
    (p+65+2^(Extractor.width V E)) dst (leafBase (Fintype.card V) (pathWidth V)) 2

theorem readForest_spec (one : s.regs 1 = .inl 1) (h : LocalTransfers A xs)
    (len : xs.length ≤ N+M)
    (src : OutputsSlice s.mem (p+65+((L₁).output-1)) (Extractor.result L₁ xs))
    (space : p+65+2^W₀+xs.length*3 < 2^w)
    (small : (L₀).scratch < 2^w) (sep : dst+3*xs.length+3 ≤ p) :
    ∃ t, ExecWithin w (readForest V E p dst) s t (39*xs.length+34) ∧
      OutputsSlice t.mem dst (localCells A xs) ∧
      (∀ i, i < dst ∨ p+65+2^W₀+xs.length*3 ≤ i → t.mem i = s.mem i) := by
  have fit := Extractor.room (Fintype.equivFin V).toEmbedding (Fintype.equivFin E).toEmbedding
  change (L₀).output + 9*(N+M) + 20 < 2^W₀ at fit
  unfold initialLayout at small
  rw [workspace] at small
  have bound : base+2*A.card < 2^w := by
    have := card_le_univ A
    unfold leafBase
    rw [mul_assoc 32] at small
    omega
  have key (v : V) (hv : v ∈ A) : base+2*localIndex A v < 2^w := by
    have := localIndex_lt hv
    omega
  rw [Extractor.result,forest_shipments h] at src
  exact COO.Stream.fromAddresses_spec (p := p+65+((L₀).output-1)) (q := p+65+2^W₀)
    (a := base) (d := 2) (xs := xs) (row := localIndex A) (col := localIndex A)
    one (by decide) (by omega) (by omega)
    (fun x hx => key _ (h x hx).1) (fun x hx => key _ (h x hx).2)
    (by omega) space (by omega) (by omega) (by omega) src

end GraphAlgorithms.Congestion.Network.Regional

import Algorithms.Graph.FairFlow.FlowRows
import Algorithms.Graph.FairFlow.FinishForest

/-! Bound the virtual node addresses and all three output streams
by the same extent used for extraction and rollback. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {A W L C : Finset V}
    {w p q z r lo hi : ℕ} {s : D} {d : V → ℝ}
local notation "N" => Fintype.card V
local notation "base" => leafBase N (pathWidth V)
variable [Fintype E] {G : Network V E} {y : E → ℝ} {u : ℝ}
local notation "nodes" => nodeBase N (pathWidth V)
local notation "keys" => ordinaryKeys G A
local notation "count" => List.length (ordinaryKeys G A)
variable [DecidableEq E] {j o : ℕ}
open Extractor
local notation "M" => Fintype.card E
local notation "W₀" => Extractor.width V E
local notation "L₁" => forestLayout G A
local notation "f" => scaledFlow G A C y u
local notation "supply" => leftMass (W \ C) L d
local notation "target" => masked ((W \ C) \ L) d
local notation "data" => recordsIn (G.induced A) L₁ supply target f
local notation "start" => o+65+LayoutData.scratch L₁+17

theorem ordinary_count (G : Network V E) (A : Finset V) :
    (ordinaryKeys G A).length = (live (G.induced A).cap).card := by
  exact (ordinaryKeys_spec G A).size.trans (Fintype.card_coe _)

theorem forest_bounds (room : o+65+2^W₀ < 2^w) :
    start+(data).length < o+65+2^W₀ ∧ base+2*A.card < 2^w ∧ nodes+3*count < 2^w := by
  have len := record_count (G.induced A) L₁ supply target f
  have v := card_le_univ A
  have e : count ≤ M := (ordinary_count G A).trans_le (card_le_univ _)
  have sp := Extractor.space (Fintype.equivFin V).toEmbedding (Fintype.equivFin E).toEmbedding
  have cap := sp.work
  have high := sp.cuts
  have fit := Extractor.room (Fintype.equivFin V).toEmbedding (Fintype.equivFin E).toEmbedding
  dsimp only at fit
  have equal : (L₁).scratch = (initialLayout V E).scratch := rfl
  have extent := workspace (b := pathWidth V) (Fintype.equivFin V).toEmbedding
    (Fintype.equivFin E).toEmbedding
  dsimp only at extent
  unfold initialLayout at equal
  unfold leafBase nodeBase
  rw [mul_assoc 32] at extent ⊢
  omega

end GraphAlgorithms.Congestion.Network.Regional

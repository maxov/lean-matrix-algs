import Algorithms.Graph.FairFlow.FinishTrim
import Algorithms.Graph.FairFlow.RemovedColumn

/-! Initialize the pruning accumulator directly after the supply.
Both arrays use the original regional vertex order. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] {G : Network V E}
    {b q w n m a p H endAt : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b
variable [DecidableEq V] [Fintype E] [DecidableEq E] {order : Fin m ≃ E}
    {tape : Tape V b (confidence b b)} {game : Block}
local notation "top" => Incidences.limit a N m
variable {ps : List (V → V)} {l : Layout (Fintype.card V)} {x : Region V b (confidence b b)}
local notation "T" => gameRounds b (confidence b b)
variable {xs : List (Region V b (confidence b b))} {ys : List (V × List V)} {i : ℕ}
local notation "live" => RoundFrame G order q a w endAt ps l x xs ys
variable {A : Finset V} {y : Position V} {r : ℕ}

def PruneInput (G : Network V E) : GameMemory V :=
  fun ps l A i y mem => Supplied G ps l A i y mem ∧
    OutputsSlice mem (l.supply+A.card) (flags A (A \ y.active))

theorem RoundFrame.preparePrune (h : live T s) (data : Supplied G ps l x.vertices T y s.mem)
    (space : l.supply+x.vertices.card+x.vertices.card ≤ endAt) :
    ∃ t, ExecWithin w (trimWorkspace removedColumn) s t (67*G.regionCharge b K x) ∧
      live T t ∧ PruneInput G ps l x.vertices T y t.mem ∧ Preserved l endAt s t := by
  have le := h.toCall.bounds.2.2.2.bounds
  have tmp : l.tmp = l.mask+N := rfl
  have fit := space.trans_lt h.room
  obtain ⟨t,go,f,⟨col,bits⟩,keep⟩ := h.withTrim (game := removedColumn)
    (H := x.vertices.card*9+6) (by omega)
    (fun m => OutputsSlice m l.supply (column x.vertices
        (G.trimSupply x.vertices (x.vertices \ y.active))) ∧
      OutputsSlice m (l.supply+x.vertices.card) (flags x.vertices (x.vertices \ y.active))) (by
      intro d fr ptr same
      have act := flags_keep (t := d) data.1 (fun j hj => same j (by omega))
      obtain ⟨u,run,out,k,rest⟩ := removedColumn_spec ⟨fr.active.data.one,fr.active.len⟩ fr.size
        fr.active.data.tmp ptr (by unfold Layout.supply; omega) fit act
      refine ⟨u,run,k,fun j hj => rest j (by omega),?_,out⟩
      apply Algebraic.Record.keepSlice data.2
      intro j hj hi
      rw [column_length] at hi
      exact (rest j (by omega)).trans (same j (by omega)))
  have := G.induced_size x.vertices
  exact ⟨t,go.mono (by rw [regionCharge]; omega),f,
    ⟨⟨flags_keep data.1 (fun j hj => keep j (by omega)),col⟩,bits⟩,
    fun j hj => keep j (by omega)⟩

theorem prepareRemoved (space : bound (top+N+N) N b+roundRegs.length+N+N ≤ endAt) :
    TrimPrep G order b q a w 67 endAt (Supplied G) (PruneInput G) (trimWorkspace removedColumn) := by
  intro ps l x xs ys y d rounds frame data _
  have le : l.limit ≤ bound (top+N+N) N b := by rw [frame.layoutEq]; exact fits_level _ frame.level
  have := card_le_univ x.vertices
  exact frame.preparePrune data (by unfold Layout.supply; omega)

theorem CompactTrims.preparePrune (h : CompactTrims G order b q a w H endAt (PruneInput G) game)
    (space : bound (top+N+N) N b+roundRegs.length+N+N ≤ endAt) :
    CompactTrims G order b q a w (67+H) endAt (Supplied G)
      (.seq (trimWorkspace removedColumn) game) :=
  h.prependStep (prepareRemoved space)

end GraphAlgorithms.Congestion.Network.Traversal

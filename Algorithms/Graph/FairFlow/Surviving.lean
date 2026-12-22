import Algorithms.Graph.FairFlow.PruneCall

/-! Reuse the mask of the final game position for the vertices left
by pruning. Recompute the supply for this smaller active set. -/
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

theorem RoundFrame.survivors {R : Finset V} (h : live T s)
    (bits : OutputsSlice s.mem (l.supply+x.vertices.card) (flags x.vertices R))
    (space : l.supply+x.vertices.card+x.vertices.card ≤ endAt) :
    ∃ t, ExecWithin w (trimWorkspace survivingColumn) s t (67*G.regionCharge b K x) ∧
      live T t ∧ OutputsSlice t.mem l.mask (flags x.vertices (x.vertices \ R)) ∧
      Preserved l endAt s t := by
  have le := h.toCall.bounds.2.2.2.bounds
  have tmp : l.tmp = l.mask+N := rfl
  have lower : l.limit ≤ l.supply := Nat.le_add_right ..
  have bound := card_le_univ x.vertices
  obtain ⟨t,go,f,out,keep⟩ := h.withTrimFrom (game := survivingColumn)
    (H := x.vertices.card*9+6) le_rfl (by omega) (by omega)
    (fun m => OutputsSlice m l.mask (flags x.vertices (x.vertices \ R))) (by
      intro d fr ptr same
      have src := Algebraic.Record.keepSlice (other := d.mem) bits
        (fun j hj _ => same j (by omega))
      obtain ⟨u,run,col,k,rest⟩ := survivingColumn_spec ⟨fr.active.data.one,fr.active.len⟩ fr.size
        fr.active.data.tmp ptr (by unfold Layout.supply; omega) (space.trans_lt h.room) src
      exact ⟨u,run,k,fun j hj => rest j (by omega),col⟩)
  have := G.induced_size x.vertices
  exact ⟨t,go.mono (by rw [regionCharge]; omega),f,out,fun j hj => keep j (by omega)⟩

def resupply := (trimWorkspace survivingColumn).seq startTrim

def Resupplied (G : Network V E) (b : ℕ) : GameMemory V :=
  fun ps l A _ y => SupplyFor G l A (A \ G.pruned ps b A (A \ y.active))

theorem prepareSurvivors (space : bound (top+N+N) N b+roundRegs.length+N+N ≤ endAt) :
    TrimPrep G order b q a w 158 endAt (Pruned G b) (Resupplied G b) resupply := by
  intro ps l x xs ys y d rounds frame data _
  have le : l.limit ≤ bound (top+N+N) N b := by rw [frame.layoutEq]; exact fits_level _ frame.level
  have := card_le_univ x.vertices
  obtain ⟨v,go,fr,bits,keep⟩ := frame.survivors data (by unfold Layout.supply; omega)
  obtain ⟨u,run,f,out,safe⟩ := fr.supplyFor sdiff_subset bits (by unfold Layout.supply; omega)
  exact ⟨u,(go.seq run).mono (by omega),f,out,fun j hj => (safe j hj).trans (keep j hj)⟩

end GraphAlgorithms.Congestion.Network.Traversal

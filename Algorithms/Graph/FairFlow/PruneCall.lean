import Algorithms.Graph.FairFlow.RunPrune
import Algorithms.Graph.FairFlow.PreparePrune

/-! Run all pruning tests above the retired matrix history. The two
shared table streams start beyond the regional workspace. -/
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

def tables (G : Network V E) (r w : ℕ) : Background V :=
  fun ps => TestTables G ps r w

omit [DecidableEq E] in
theorem tables_stable : StableAbove (tables G endAt w) endAt :=
  fun _ _ _ h keep => TestTables.keep h keep

def WithTests (G : Network V E) (r w : ℕ) (I : GameMemory V) : GameMemory V :=
  WithBackground (tables G r w) I

def Pruned (G : Network V E) (b : ℕ) : GameMemory V :=
  fun ps l A _ y mem => OutputsSlice mem (l.supply+A.card)
    (flags A (G.pruned ps b A (A \ y.active)))

def prunePrice (b : ℕ) := b*60+75

theorem RoundFrame.prune (h : live T s)
    (data : WithTests G endAt w (PruneInput G) ps l x.vertices T y s.mem)
    (space : l.supply+4*x.vertices.card+N ≤ endAt) :
    ∃ t, ExecWithin w (trimWorkspace (runPrune b endAt)) s t (prunePrice b*G.regionCharge b K x) ∧
      live T t ∧ WithTests G endAt w (Pruned G b) ps l x.vertices T y t.mem ∧
      Preserved l endAt s t := by
  have le := h.toCall.bounds.2.2.2.bounds
  have low : l.limit ≤ l.supply := Nat.le_add_right ..
  obtain ⟨t,go,f,out,keep⟩ := h.withTrim (game := runPrune b endAt)
    (H := (ps.length+1)*(60*x.vertices.card+38)+14) (by omega)
    (Pruned G b ps l x.vertices T y) (by
      intro d fr ptr same
      have tables := data.2.keep (other := d.mem) (fun j hj => same j (by omega))
      have bound := fr.active.data.active
      obtain ⟨u,run,bits,rest⟩ := runPrune_spec (R := x.vertices \ y.active) b tables
        ⟨fr.active.data.one,fr.active.len⟩ fr.size fr.levels fr.active.data.src ptr
        fr.active.data.zero fr.weights.ncell fr.toCall.vertices.1 (by omega) space
        fr.active.data.head.1
        (Algebraic.Record.keepSlice data.1.1.2 (fun j hj _ => same j (by omega)))
        (Algebraic.Record.keepSlice data.1.2 (fun j hj _ => same j (by omega)))
      exact ⟨u,run,Frame.savedList run _ (by rfl),fun j hj => rest j (by omega),bits⟩)
  refine ⟨t,go.mono ?_,f,⟨out,data.2.keep (fun j hj => keep j (by omega))⟩,
    fun j hj => keep j (by omega)⟩
  have := G.induced_size x.vertices
  have cost := Nat.mul_le_mul (show ps.length+1 ≤ b from h.level)
    (show 60*x.vertices.card+38 ≤ 60*G.regionCharge b K x by rw [regionCharge]; omega)
  rw [prunePrice,Nat.add_mul (b*60),Nat.mul_assoc b]
  unfold regionCharge at cost ⊢
  omega

theorem CompactTrims.prune (h : CompactTrims G order b q a w H endAt
    (WithTests G endAt w (Pruned G b)) game)
    (space : bound (top+N+N) N b+roundRegs.length+4*N+N ≤ endAt) :
    CompactTrims G order b q a w (prunePrice b+H) endAt (WithTests G endAt w (PruneInput G))
      (.seq (trimWorkspace (runPrune b endAt)) game) := by
  apply h.prepend
  intro ps l x xs ys y d frame data
  have le : l.limit ≤ bound (top+N+N) N b := by rw [frame.layoutEq]; exact fits_level _ frame.level
  have := card_le_univ x.vertices
  exact frame.prune data (by unfold Layout.supply; omega)

end GraphAlgorithms.Congestion.Network.Traversal

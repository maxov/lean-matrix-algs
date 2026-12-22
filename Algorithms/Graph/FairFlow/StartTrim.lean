import Algorithms.Graph.FairFlow.ComputeSupply
import Algorithms.Graph.FairFlow.MatchRegion

/-! Transition from the last game position to pruning. The saved
registers and the supply vector replace the projection history. -/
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

def Layout.supply (l : Layout n) := l.limit+roundRegs.length

def startTrim : Block :=
  .seq (.op (.alu .wordAdd 22 ![18,3])) (useWorkspace computeSupply)

def Supplied (G : Network V E) : GameMemory V :=
  fun _ l A _ y mem =>
    OutputsSlice mem l.mask (flags A y.active) ∧
    OutputsSlice mem l.supply (column A (G.trimSupply A (A \ y.active)))

theorem RoundFrame.supply (h : live T s) (sub : y.active ⊆ x.vertices)
    (act : OutputsSlice s.mem l.mask (flags x.vertices y.active))
    (space : l.supply+x.vertices.card ≤ endAt) :
    ∃ t, ExecWithin w startTrim s t (91*G.regionCharge b K x) ∧ live T t ∧
      Supplied G ps l x.vertices T y t.mem ∧ Preserved l endAt s t := by
  have le := h.toCall.bounds.2.2.2.bounds
  have lim := h.room
  unfold Layout.supply at space
  have add := exec_wordAdd (dst := 22) h.active.data.tmp h.size (by omega : l.limit < 2^w)
  let v := s.set 22 (.inl l.limit)
  have frame : live T v := h.recover add.within rfl (by rfl) (fun _ _ => rfl)
  obtain ⟨t,run,ready,_,out,keep⟩ := frame.protect (game := computeSupply)
    (H := 42*G.regionSize x.vertices+30) le_rfl (r := l.limit) rfl (by omega) (by omega)
    (fun m => OutputsSlice m l.supply
      (column x.vertices (G.trimSupply x.vertices (x.vertices \ y.active)))) (by
      intro d f ptr push
      have mask := flags_keep (t := d) act
        (fun j hj => push.mem j (by simp; omega))
      obtain ⟨u,go,k,fr,values⟩ := computeSupply_spec f sub ptr (by omega) space mask
      exact ⟨u,go,k,fun j hj => fr j (by omega),values⟩)
  refine ⟨t,(add.within.seq run).mono ?_,ready,
    ⟨flags_keep act (fun j hj => keep j (by omega)),out⟩,fun j hj => keep j (by omega)⟩
  rw [show roundRegs.length = 15 by rfl,regionCharge]
  omega

theorem Trims.supplied (h : Trims G order b q a w H endAt (Supplied G) game)
    (space : bound (top+N+N) N b+roundRegs.length+N ≤ endAt) :
    Trims G order b q a w (91+H) endAt (represented G endAt) (.seq startTrim game) := by
  intro ps l x xs ys y d rounds fr state legal
  have le : l.limit ≤ bound (top+N+N) N b := by rw [fr.layoutEq]; exact fits_level _ fr.level
  have size := card_le_univ x.vertices
  obtain ⟨t,run,ready,data,safe⟩ := fr.supply legal.subset state.2
    (by unfold Layout.supply; omega)
  obtain ⟨u,go,active,wt,ptr,mask,keep⟩ := h ps l x xs ys y t ready data legal
  exact ⟨u,(run.seq go).mono (by rw [Nat.add_mul]),active,wt,ptr,mask,
    fun i hi => (keep i hi).trans (safe i hi)⟩

end GraphAlgorithms.Congestion.Network.Traversal

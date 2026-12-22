import Algorithms.Graph.FairFlow.TrimWorkspace
import Algorithms.Graph.FairFlow.ComputeSupply
import Algorithms.Graph.FairFlow.TrimPrep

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

def startTrim := trimWorkspace computeSupply

def SupplyFor (G : Network V E) (l : Layout (Fintype.card V)) (A W : Finset V)
    (mem : ℕ → ℕ ⊕ ℝ) :=
  OutputsSlice mem l.mask (flags A W) ∧
  OutputsSlice mem l.supply (column A (G.trimSupply A (A \ W)))

def Supplied (G : Network V E) : GameMemory V :=
  fun _ l A _ y => SupplyFor G l A y.active

theorem RoundFrame.supplyFor {W : Finset V} (h : live T s) (sub : W ⊆ x.vertices)
    (act : OutputsSlice s.mem l.mask (flags x.vertices W))
    (space : l.supply+x.vertices.card ≤ endAt) :
    ∃ t, ExecWithin w startTrim s t (91*G.regionCharge b K x) ∧ live T t ∧
      SupplyFor G l x.vertices W t.mem ∧ Preserved l endAt s t := by
  have le := h.toCall.bounds.2.2.2.bounds
  obtain ⟨t,run,ready,out,keep⟩ := h.withTrim (game := computeSupply)
    (H := 42*G.regionSize x.vertices+30) (by omega)
    (fun m => OutputsSlice m l.supply
      (column x.vertices (G.trimSupply x.vertices (x.vertices \ W)))) (by
      intro d f ptr push
      have mask := flags_keep (t := d) act
        (fun j hj => push j (by omega))
      obtain ⟨u,go,k,fr,values⟩ := computeSupply_spec f sub ptr (by unfold Layout.supply; omega) space mask
      exact ⟨u,go,k,fun j hj => fr j (by omega),values⟩)
  refine ⟨t,run.mono ?_,ready,
    ⟨flags_keep act (fun j hj => keep j (by omega)),out⟩,fun j hj => keep j (by omega)⟩
  rw [regionCharge]
  omega

theorem RoundFrame.supply (h : live T s) (sub : y.active ⊆ x.vertices)
    (act : OutputsSlice s.mem l.mask (flags x.vertices y.active))
    (space : l.supply+x.vertices.card ≤ endAt) :
    ∃ t, ExecWithin w startTrim s t (91*G.regionCharge b K x) ∧ live T t ∧
      Supplied G ps l x.vertices T y t.mem ∧ Preserved l endAt s t :=
  h.supplyFor sub act space

theorem prepareSupply (space : bound (top+N+N) N b+roundRegs.length+N ≤ endAt) :
    TrimPrep G order b q a w 91 endAt (represented G endAt) (Supplied G) startTrim := by
  intro ps l x xs ys y d rounds fr state legal
  have le : l.limit ≤ bound (top+N+N) N b := by rw [fr.layoutEq]; exact fits_level _ fr.level
  have size := card_le_univ x.vertices
  exact fr.supply legal.subset state.2 (by unfold Layout.supply; omega)

theorem Trims.supplied (h : Trims G order b q a w H endAt (Supplied G) game)
    (space : bound (top+N+N) N b+roundRegs.length+N ≤ endAt) :
    Trims G order b q a w (91+H) endAt (represented G endAt) (.seq startTrim game) :=
  h.prepend (prepareSupply space)

end GraphAlgorithms.Congestion.Network.Traversal

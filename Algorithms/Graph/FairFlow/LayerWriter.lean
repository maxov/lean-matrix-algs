import Algorithms.Graph.FairFlow.UpdateStream
import Algorithms.Graph.FairFlow.UpdateWeights
import Algorithms.Graph.FairFlow.RoundWorkspace

/-! Write one operator directly at the history cursor. The shipment
arrays live above the saved registers, so the result may overwrite
the original weights. -/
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
variable {us : List (Shipment V)} {j : ℕ} {d : V → ℝ} {y' : Position V} {P : V → V}

def localCells (A : Finset V) (us : List (Shipment V)) :=
  COO.triplesEnc.encode (COO.numbered (localIndex A) (localIndex A) us)

def layerCells (A : Finset V) (d : V → ℝ) (us : List (Shipment V)) :=
  localCells A (projectionRecords A d us)

omit [DecidableEq E] in
theorem UpdateStream.output (h : UpdateStream G P A y y' us)
    (active : OutputsSlice s.mem l.mask (flags A y'.active))
    (data : OutputsSlice s.mem j (layerCells A (masked y'.active (G.rootWeight P A)) us))
    (ptr : s.regs 6 = .inl (j+(layerCells A (masked y'.active (G.rootWeight P A)) us).length))
    (fit : j+(layerCells A (masked y'.active (G.rootWeight P A)) us).length+A.card ≤ endAt) :
    LayerOutput G l A y y' j endAt s := by
  refine ⟨active,_,h.advances,?_⟩
  simp only [COO.Chain.record,orderedLayer_triples h.localKeys]
  exact ⟨data,ptr,fit⟩

theorem localCells_length (A : Finset V) (us : List (Shipment V)) :
    (localCells A us).length = 3*us.length+3 := COO.numbered_length ..

theorem layerCells_length (A : Finset V) (d : V → ℝ) (us : List (Shipment V)) :
    (layerCells A d us).length = 3*(2*us.length+A.card)+3 := by
  rw [layerCells,localCells_length,(projection_perm ..).length_eq]
  simp only [projectionStream,List.length_map,List.length_append,length_toList]
  omega

def LayerWriter (V : Type) [Fintype V] [DecidableEq V] (w H r endAt : ℕ) (game : Block) :=
  ∀ (A : Finset V) (d : V → ℝ) (us : List (Shipment V)) (p j : ℕ) (s : D),
    LocalTransfers A us → Kernel.Bounds s A.card → s.regs 0 = .inl 0 →
    s.regs 18 = .inl p → s.regs 6 = .inl j → s.regs 22 = .inl (r+roundRegs.length) →
    p+A.card ≤ j → j+(layerCells A d us).length+A.card ≤ r →
    r+roundRegs.length+(localCells A us).length ≤ endAt → endAt < 2^w →
    OutputsSlice s.mem p (column A d) →
    OutputsSlice s.mem (r+roundRegs.length) (localCells A us) →
    ∃ t, ExecWithin w game s t (H*(A.card+us.length+1)) ∧
      OutputsSlice t.mem j (layerCells A d us) ∧
      t.regs 6 = .inl (j+(layerCells A d us).length) ∧
      (∀ i ∈ ([0,1,22] : List Reg), t.regs i = s.regs i) ∧
      ∀ k, k < p ∨ (p+A.card ≤ k ∧ k < j) ∨
        (r ≤ k ∧ k < r+roundRegs.length) ∨ endAt ≤ k → t.mem k = s.mem k

end GraphAlgorithms.Congestion.Network.Traversal

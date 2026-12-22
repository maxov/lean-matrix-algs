import Algorithms.Graph.FairFlow.VisitMask

/-! Contract for the hierarchy part of the online program. The sampler
and final refinement only depend on the returned rows and header. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Network V E}
    {b q w m a H endAt : ℕ} {order : Fin m ≃ E} {game : Block}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b
local notation "top" => Incidences.limit a N m

def BuildRows (G : Network V E) (order : Fin m ≃ E) (b q a w H endAt : ℕ)
    (code : Code real 25) : Prop :=
  letI : FairRoutine V E := computedRoutine b
  ∀ ⦃tape : Tape V b (confidence b b)⦄ ⦃z : Data real 25⦄ ⦃p : ℕ⦄,
    G.measuredCalls b tape → Draws q a tape (view (localReg 1) z) →
    Incidences.Input (view (localReg 1) z) (Fintype.card V) a p →
    OutputsSlice z.mem p (G.indexedBy order).cells →
    z.regs 24 = .inl b → p+3*m+3 ≤ q → 72 < 2^w →
    let n := Fintype.card V
    let addr := Incidences.limit a n m
    ∃ t, ExecWithin w code z t (graphCost n m b H) ∧
      OutputsSlice t.mem (addr+n) ((id::(G.generate b (confidence b b) tape).1).flatMap
        (Refinement.row (Fintype.equivFin V))) ∧
      t.regs 24 = .inl 0 ∧ Locations n a addr t ∧
      ∀ j, 3 ≤ j → j < a ∨ endAt ≤ j → t.mem j = z.mem j

theorem LocalMask.buildRows (h : LocalMask G order b q a w H endAt game)
    (limit : bound (top+N+N) N b ≤ endAt) (room : endAt < 2^w) :
    BuildRows G order b q a w H endAt (fromGraph game) := by
  intro tape z p measured data input edges count sep wide
  exact h.fromTable measured data input edges count sep wide limit room

end GraphAlgorithms.Congestion.Network.Traversal

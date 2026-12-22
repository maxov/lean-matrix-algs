import Algorithms.Graph.FairFlow.TableLevel

/-! Compute the tables at each level before the first visit. All calls
at this level read the same tables, including calls on small regions. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Network V E}
    {b q w m a p H endAt : ℕ} {s t : Data real 25}
    {order : Fin m ≃ E} {game : Block} {tape : Tape V b (confidence b b)}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b
local notation "top" => Incidences.limit a N m
local notation "tableEnd" => testLimit endAt b N

def TableMask (G : Network V E) (order : Fin m ≃ E) (b q a w H endAt : ℕ) (game : Block) :=
  MaskFor G b w H endAt game (fun ps l x d =>
    Call G order q a w endAt ps l x d ∧ shared G endAt w ps d)

def fromTables (endAt : ℕ) (game : Block) : Code real 25 :=
  .seq startGraph (Algebraic.play 0 1 (preparedLevel (tableLevel endAt) game))

def tableCost (n m b H : ℕ) :=
  n*18+m*27+35+preparedCost n m b H (testTime n m b+15)

theorem TableMask.fromTable (run : TableMask G order b q a w H endAt game)
    (measured : G.measuredCalls b tape) (data : Draws q a tape (view (localReg 1) s))
    (input : Incidences.Input (view (localReg 1) s) N a p)
    (edges : OutputsSlice s.mem p (G.indexedBy order).cells)
    (count : s.regs 24 = .inl b) (sep : p+3*m+3 ≤ q) (wide : 72 < 2^w)
    (limit : bound (top+N+N) N b+3 ≤ endAt) (room : tableEnd < 2^w) :
    letI : FairRoutine V E := computedRoutine b
    ∃ t, ExecWithin w (fromTables endAt game) s t (tableCost N m b H) ∧
      OutputsSlice t.mem (top+N) ((id::(G.generate b K tape).1).flatMap (Refinement.row enumV)) ∧
      t.regs 24 = .inl 0 ∧ Locations N a top t ∧
      ∀ j, 3 ≤ j → j < a ∨ tableEnd ≤ j → t.mem j = s.mem j := by
  let _ : FairRoutine V E := computedRoutine b
  have high : endAt ≤ tableEnd :=
    le_trans (by omega : endAt ≤ endAt+b*N+N*N) (le_max_left ..)
  have addr := data.space
  have size : Fintype.card E = m := (Fintype.card_congr order.symm).trans (Fintype.card_fin m)
  unfold fromTables tableCost
  refine fromGraphUsing_spec input edges count (by omega) wide ?_ (by omega) room
  intro u h
  have adj := Incidences.adjacency order G
  have setup := h.weights.setupRows adj h.first (by omega) limit room
  have calls := MaskFor.during (outer := tableEnd) (shared G endAt w) run
    (fun _ _ _ haveTables keep pos => (haveTables pos).keep keep)
    measured data h (by omega) (high.trans_lt room)
  have go := preparedHierarchy setup calls adj h.weights.toWeightInput le_rfl h.first (by omega)
    high room h.head h.count
  rw [size] at go
  exact go

end GraphAlgorithms.Congestion.Network.Traversal

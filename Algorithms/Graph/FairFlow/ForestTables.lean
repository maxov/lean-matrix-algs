import Algorithms.Graph.FairFlow.ReserveForest
import Algorithms.Graph.FairFlow.CompilePrune

/-! Pair each level's test tables with a single permanent empty forest.
The extra cost of installing the latter is paid only once per graph. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Network V E}
    {b q w m a p H endAt outer F : ℕ} {s t : Data real 25}
    {order : Fin m ≃ E} {game : Block} {tape : Tape V b (confidence b b)}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b
local notation "top" => Incidences.limit a N m
local notation "tableEnd" => testLimit endAt b N

def ForestTables (G : Network V E) (r b w : ℕ) : Background V :=
  fun ps mem => TestTables G ps r w mem ∧ Reserved G (testLimit r b N) w mem

omit [DecidableEq E] in
theorem ForestTables.tests (ps : List (V → V)) (mem : ℕ → ℕ ⊕ ℝ)
    (h : ForestTables G endAt b w ps mem) : TestTables G ps endAt w mem := h.1

omit [DecidableEq E] in
theorem forest_stable (room : tableEnd+(initialLayout V E).scratch < 2^w) :
    StableAbove (ForestTables G endAt b w) endAt := by
  have high : endAt ≤ tableEnd :=
    le_trans (by omega : endAt ≤ endAt+b*N+N*N) (le_max_left ..)
  exact fun _ _ _ h keep => ⟨h.1.keep keep,(reserveForest_spec (G := G) room).stable
    _ _ h.2 (fun j hj => keep j (high.trans hj))⟩

def withForest (V E : Type) [Fintype V] [Fintype E] (r b : ℕ) (game : Block) : Code real 25 :=
  .seq (reserveForest V E (testLimit r b (Fintype.card V))) (fromTables r game)

theorem MaskFor.forest (g : G.Input b)
    (run : MaskFor G b w H endAt game (fun ps l x d =>
      Call G order q a w endAt ps l x d ∧ ForestTables G endAt b w ps d.mem))
    (limit : bound (top+N+N) N b+3 ≤ endAt)
    (room : tableEnd+(initialLayout V E).scratch < 2^w) :
    BuildRows G order b q a w (tablePrice b H+installRate b)
      (tableEnd+(initialLayout V E).scratch) (withForest V E endAt b game) := by
  have price := reserve_price g
  have size : Fintype.card E = m := (Fintype.card_congr order.symm).trans (Fintype.card_fin m)
  have le : 4*(initialLayout V E).scratch+29 ≤ installRate b*(N+2*m+1) := by
    simpa only [← size] using price
  refine MaskFor.install ?_ (reserveForest_spec (G := G) room) le g.pos limit room
  intro ps l d A u xs ys s x h
  exact run ps l d A u xs ys s ⟨h.1,h.2.1 h.1.vertices.2,h.2.2⟩

end GraphAlgorithms.Congestion.Network.Traversal

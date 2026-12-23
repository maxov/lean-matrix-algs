import Algorithms.Graph.FairFlow.Theory.Traversal
import Algorithms.Structures.Traversal.DiscoveryLoop
import Algorithms.Structures.Traversal.LinkScan
import Algorithms.Graph.FairFlow.TreeMoves

/-! Materialize each oriented edge in a six-cell record. Keep the root records and their stack in separate pages so the same scan works on disconnected graphs. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}

namespace ForestScan
open RAMLib.Algebraic RAMLib.Sequence Indexed.Transfers
variable [DecidableEq E]

def dir (a : ℕ) (v : V) := base a 9 + loc v
def node (a : ℕ) (x : E × Bool) := base a 12 + pairedIndex x*6
def root (a : ℕ) (v : V) := base a 11 + loc v*6

def payload (G : Network V E) (x : E × Bool) : Cells :=
  [.inl (loc (G.parent x)),.inl (loc x.1),.inr (if x.2 then -1 else 1)]

def fields (G : Network V E) (x : E × Bool) : Cells :=
  .inl 1 :: .inl (loc (G.child x)) :: payload G x

def layout (G : Network V E) (a : ℕ) : Discovery.Layout V (Ticket V E) (E × Bool) where
  low := base a 7
  dir := base a 9
  stack := base a 10
  table := base a 11
  high := base a 14
  index := loc
  addr := Sum.elim (root a) (node a)
  next := G.searchNext
  payload := Sum.elim (fun _ => [.inl 0,.inl 0,.inr 0]) (payload G)
  encode x := .inl (loc (G.child x)) :: payload G x

def arcs (G : Network V E) (a : ℕ) :=
  LinkTable.stream G.parent (dir a) (node a) (fields G) (pairedOrder E)

omit [DecidableEq E] [DecidableEq V] in
theorem arcs_length (G : Network V E) (a : ℕ) : (arcs G a).length = 14*Fintype.card E := by
  rw [arcs,LinkTable.stream_length (fun _ => rfl),pairedOrder_length,Fintype.card_prod,Fintype.card_bool]
  omega

structure Room (G : Network V E) (w a : ℕ) : Prop where
  vertices : 8*Fintype.card V < a
  edges : 8*Fintype.card E < a
  fit : 64+32*a < 2^w

omit [DecidableEq E] [DecidableEq V] in
theorem Room.field (h : Room G w a) (x : E × Bool) : Record.Valid w (fields G x) := by
  have hv := h.vertices
  have he := h.edges
  have fit := h.fit
  have v (i : V) : loc i < 2^w := lt_trans (Fintype.equivFin V i).isLt (by omega)
  have e (i : E) : loc i < 2^w := lt_trans (Fintype.equivFin E i).isLt (by omega)
  simp [Record.Valid,fields,payload,admissible,v,e]
  rintro rfl; simp at fit

omit [DecidableEq E] [DecidableEq V] in
theorem Room.space (h : Room G w a) :
    LinkTable.Space w (base a 9) (base a 12) (base a 14) (dir (V := V) a) (node a) (fields G) := by
  obtain ⟨n,m,b⟩ := h
  have count : Fintype.card (E × Bool) = Fintype.card E*2 := by simp
  refine ⟨?_,?_,?_,by omega,?_,?_,fun _ _ eq => loc_inj (Nat.add_left_cancel eq),?_,
    fun _ => rfl,Room.field ⟨n,m,b⟩⟩
  · change 64+9*a ≤ 64+12*a; omega
  · change 64+12*a ≤ 64+14*a; omega
  · change 64+14*a < 2^w; omega
  · intro v
    have : loc v < Fintype.card V := (Fintype.equivFin V v).isLt
    change 64+9*a ≤ 64+9*a+loc v ∧ 64+9*a+loc v < 64+12*a
    omega
  · intro x
    have : pairedIndex x < Fintype.card (E × Bool) := pairedIndex_lt x
    change 64+12*a ≤ 64+12*a+pairedIndex x*6 ∧ 64+12*a+pairedIndex x*6+6 ≤ 64+14*a
    omega
  intro x y ne
  have : pairedIndex x ≠ pairedIndex y := pairedIndex_injective.ne ne
  unfold node
  omega

theorem Room.layout (h : Room G w a) : Discovery.Fits G.search (ForestScan.layout G a) w := by
  have sp := h.space
  obtain ⟨n,m,b⟩ := h
  refine ⟨?_,?_,?_,?_,sp.bound,sp.one,loc_inj,?_,?_,G.search_linked,?_,?_,?_⟩
  · change 64+7*a ≤ 64+9*a; omega
  · change 64+9*a ≤ 64+10*a; omega
  · change 64+10*a ≤ 64+11*a; omega
  · change 64+11*a ≤ 64+14*a; omega
  · intro v
    have : loc v < Fintype.card V := (Fintype.equivFin V v).isLt
    change 64+9*a+loc v < 64+10*a
    omega
  · rintro (v|x)
    · have : loc v < Fintype.card V := (Fintype.equivFin V v).isLt
      change 64+11*a ≤ 64+11*a+loc v*6 ∧ 1 < 64+11*a+loc v*6 ∧ 64+11*a+loc v*6+6 ≤ 64+14*a
      omega
    have lo := (sp.nodes x).1
    change 64+12*a ≤ node a x at lo
    exact ⟨by change 64+11*a ≤ node a x; omega,by change 1 < node a x; omega,(sp.nodes x).2⟩
  · rintro (_|_) <;> rfl
  · rintro (v|x)
    · simp [ForestScan.layout,Record.Valid,admissible]
    exact fun i hi => sp.valid x i (.tail _ (.tail _ hi))
  rintro (v|x) y eq
  · contradiction
  change some x = some y at eq
  cases eq
  rfl

theorem records_eq (G : Network V E) (a : ℕ) :
    Discovery.records (layout G a) (G.search.visit G.searchSteps ∅ (roots V E)) = tree G := by
  rw [visit_spanning,tree,cells,moves,← List.map_reverse,List.flatMap_map]
  rfl

end ForestScan
end GraphAlgorithms.Congestion.Network.Balance

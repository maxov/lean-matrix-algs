import Algorithms.Graph.FairFlow.LevelSegment
import Algorithms.Graph.FairFlow.RegionalLabels
import Algorithms.Graph.FairFlow.RegionalStream
import Algorithms.Graph.FairFlow.Theory.Fee

/-! The four occupied parts of the caller's workspace. Neither
the header nor the target addresses need abstract test indices. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {b p w r : ℕ} {ps : List (V → V)} {U : Finset V}
    {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
    {s : Data real r} {a : ℝ}
local notation "H" => reindex (mapVertices (compact G U c nn) (vertices U)) (arcs G c nn)
local notation "parts'" => numberLevels (vertices U) (parts (regionOrder U) ps)
local notation "src'" => vertices U (hub U source)
local notation "dst'" => vertices U (hub U sink)
local notation "L" => capacityBits b
local notation "Y" => inverseLimit b
local notation "T" => iterations L (qualityLimit b) Y
local notation "δ" => 1/(precision L Y : ℝ)
local notation "z" => solve G b ps c nn (regionOrder U) (vertices U) (arcs G c nn)

def arcCount (G : Network V E) (U : Finset V) (c : Option Bool → V → ℝ)
    (nn : ∀ i v, v ∈ U → 0 ≤ c i v) := (live (G.attach U c nn).cap).card

def rowPitch (n m k : ℕ) := LevelOrder.pitch (n+3) m (k+1)

def arguments (b n m k : ℕ) (a : ℝ) :=
  let l := capacityBits b
  let y := inverseLimit b
  LevelOrder.header (n+3) m (k+1) (iterations l (qualityLimit b) y) l (stages l y)
    (1/(precision l y : ℝ)) a

def ownerRows (U : Finset V) (ps : List (V → V)) :=
  let xs := regionalRows U ps
  (Indexed.Levels.blank (U.card+3) (ps.length+1) ++ Indexed.Levels.rows 1 xs).set
    (U.card+1) (.inl 0)

def arcCells (G : Network V E) (U : Finset V) (c : Option Bool → V → ℝ) :=
  COO.triplesEnc.encode (COO.numbered (address U) (address U) (ordinary G U ++ stars U c))

structure Payload (G : Network V E) (ps : List (V → V)) (U : Finset V)
    (c : Option Bool → V → ℝ) (nn : ∀ i v, v ∈ U → 0 ≤ c i v)
    (p : ℕ) (mem : ℕ → Cell) : Prop where
  owners : OutputsSlice mem (Segment.page p (rowPitch U.card (arcCount G U c nn) ps.length) 1)
    (ownerRows U ps)
  graph : OutputsSlice mem (Segment.page p (rowPitch U.card (arcCount G U c nn) ps.length) 2)
    (arcCells G U c)

structure Prepared (G : Network V E) (b : ℕ) (ps : List (V → V)) (U : Finset V)
    (c : Option Bool → V → ℝ) (nn : ∀ i v, v ∈ U → 0 ≤ c i v) (a : ℝ)
    (p : ℕ) (mem : ℕ → Cell) : Prop extends Payload G ps U c nn p mem where
  header : OutputsSlice mem (p+24) (arguments b U.card (arcCount G U c nn) ps.length a)
  pair : OutputsSlice mem (Segment.page p (rowPitch U.card (arcCount G U c nn) ps.length) 0)
    [.inl (U.card+1),.inl (U.card+2)]

theorem count : (parts').length = ps.length+1 := by
  rw [numberLevels,List.length_map,parts_length]

theorem owners_eq :
    Balance.ownerCells _ src' (LevelOrder.layers parts') = ownerRows U ps := by
  rw [← Balance.install_source,LevelOrder.query_rows,arrays,count,key]
  rw (occs := .pos [1]) [retained_card]
  rfl

theorem Prepared.levels {mem : ℕ → Cell} (h : Prepared G b ps U c nn a p mem) :
    LevelOrder.PackedLevels H parts' src' dst' T L (stages L Y) δ a p mem := by
  constructor
  · rw [retained_card,Fintype.card_coe,count]
    exact h.header
  · rw [terminals,retained_card,Fintype.card_coe,count]
    exact h.pair
  · rw [owners_eq,retained_card,Fintype.card_coe,count]
    exact h.owners
  rw [graph_cells,retained_card,Fintype.card_coe,count]
  exact h.graph

end GraphAlgorithms.Congestion.Network.Regional

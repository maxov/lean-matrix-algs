import Algorithms.Graph.FairFlow.RegionalInput
import Algorithms.Graph.FairFlow.WriteHeader

/-! The regional call fixes the solver settings at compile time.
Both the game and trimming factors are rational. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    {G : Network V E} {b p w r : ℕ} {ps : List (V → V)} {U : Finset V}
    {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
    {s : Data real 11} {a : ℚ}
local notation "H" => reindex (mapVertices (compact G U c nn) (vertices U)) (arcs G c nn)
local notation "parts'" => numberLevels (vertices U) (parts (regionOrder U) ps)
local notation "src'" => vertices U (hub U source)
local notation "dst'" => vertices U (hub U sink)
local notation "L" => capacityBits b
local notation "Y" => inverseLimit b
local notation "T" => iterations L (qualityLimit b) Y
local notation "δ" => 1/(precision L Y : ℝ)

local notation "m" => arcCount G U c nn
local notation "size" => rowPitch U.card m ps.length

def writeArguments (b : ℕ) (a : ℚ) : Code real 11 :=
  let l := capacityBits b
  let y := inverseLimit b
  LevelOrder.writeHeader (iterations l (qualityLimit b) y) l (stages l y) (1/(precision l y : ℚ)) a

theorem writeArguments_spec (a : ℚ)
    (h : LevelOrder.Counts s (U.card+3) m (ps.length+1))
    (room : p+Segment.space size ≤ 2^w) (start : s.regs 8 = .inl (p+24)) :
    ∃ t, ExecWithin w (writeArguments b a) s t
        (4*MatrixAlgorithms.Order.orderDepth ((ps.length+1)*(U.card+3)*2)+2188) ∧
      OutputsSlice t.mem (p+24) (arguments b U.card m ps.length a) ∧
      t.regs 6 = .inl size ∧ t.regs 8 = .inl (p+88) ∧
      (∀ j : Fin 11, j.val < 5 → t.regs j = s.regs j) ∧
      ∀ j, j < p+24 ∨ p+88 ≤ j → t.mem j = s.mem j := by
  have bound := Segment.fit size
  have wide : 64+32*size < 2^w := by rw [Segment.space] at room; omega
  have ok := LevelOrder.header_valid H parts' src' (by rw [count]; omega)
    (w := w) (by rw [retained_card,Fintype.card_coe,count]; exact wide) T L (stages L Y)
    ((1/(precision L Y : ℚ) : ℚ) : ℝ) a
  rw [retained_card,Fintype.card_coe,count] at ok
  obtain ⟨t,go,out,rest⟩ := LevelOrder.writeHeader_spec h (by omega) (by omega) room start ok
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_natCast] at out
  exact ⟨t,go,out,rest⟩

end GraphAlgorithms.Congestion.Network.Regional

import Algorithms.Graph.FairFlow.RegionalOwners

/-! Reuse the terminal page for temporary labels. The owner scan
finishes before the graph page starts. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V] {G : Network V E}
    {w p q r a : ℕ} {s : D} {ps : List (V → V)} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
open Workspace
variable {c : Option Bool → V → ℝ} {nn : ∀ i v, v ∈ U → 0 ≤ c i v}
local notation "m" => arcCount G U c nn
local notation "size" => rowPitch U.card m ps.length

theorem arcCells_length (nn : ∀ i v, v ∈ U → 0 ≤ c i v) :
    (arcCells G U c).length = 3*arcCount G U c nn+3 := by
  rw [arcCells,← graph_cells G U c nn,Graph.cells_length,Fintype.card_coe]
  rfl

theorem pitch_bounds (n e k : ℕ) :
    (k+1)*(n+3) ≤ rowPitch n e k ∧ (k+2)*(n+4) ≤ rowPitch n e k ∧
      3*e+3 ≤ rowPitch n e k := by
  simp only [rowPitch,LevelOrder.pitch,Balance.stride,LevelOrder.records,
    Nat.add_mul,Nat.mul_add,one_mul]
  omega

structure Sources (s : D) (p q r a n e k l : ℕ) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  indices : s.regs 5 = .inl q
  keys : s.regs 6 = .inl r
  scratch : s.regs 7 = .inl a
  stride : s.regs 12 = .inl l
  raw : s.regs 16 = .inl (Segment.page p (rowPitch n e k) 0)
  dest : s.regs 17 = .inl (Segment.page p (rowPitch n e k) 1)
  levels : s.regs 18 = .inl (k+1)

theorem fillOwners (src : Sources s p q r a U.card m ps.length N)
    (data : TestTables G ps r w s.mem) (pos : 0 < N)
    (input : OutputsSlice s.mem q (Network.vertices enumV U))
    (graph : OutputsSlice s.mem (Segment.page p size 2) (arcCells G U c))
    (lo : q+U.card ≤ p) (space : p+Segment.space size ≤ a) (hi : a+N ≤ r) :
    ∃ t, ExecWithin w ownerProgram s t (ownerTime U.card ps.length) ∧
      Payload G ps U c nn p t.mem ∧
      ∀ j, j < p ∨ a+N ≤ j → t.mem j = s.mem j := by
  obtain ⟨raw,owners,arcs⟩ := pitch_bounds U.card m ps.length
  have := Segment.fit size
  have pages : p+152+3*size ≤ a := by unfold Segment.space at space; omega
  have zero : Segment.page p size 0 = p+152 := by norm_num [Segment.page,base]
  have one : Segment.page p size 1 = p+152+size := by norm_num [Segment.page,base,← Nat.add_assoc]
  have two : Segment.page p size 2 = p+152+2*size := by norm_num [Segment.page,base,← Nat.add_assoc]
  obtain ⟨t,go,out,fr⟩ := ownerProgram_spec data pos src.toBounds src.zero src.indices
    src.keys src.scratch src.stride src.raw src.dest src.levels (by rw [zero]; omega)
    (by rw [zero,one]; omega) (by rw [one]; omega) hi input
  refine ⟨t,go,⟨out,Record.keepSlice graph ?_⟩,fun j hj => fr j (by omega) (by omega)⟩
  intro j hj hj'
  rw [arcCells_length nn] at hj'
  exact fr j (by omega) (by omega)

end GraphAlgorithms.Congestion.Network.Regional

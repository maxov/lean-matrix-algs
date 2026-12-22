import Algorithms.Graph.FairFlow.RunPrune
import Algorithms.Graph.FairFlow.RegionalLabels
import Algorithms.Matrix.Indexed.RestrictScan

/-! The pruning tables also supply the global partitions for
regional fair calls. The same scan handles any selected subset. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {G : Network V E}
    {w p q r a : ℕ} {s : D} {ps : List (V → V)} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def regionalRows (U : Finset V) (ps : List (V → V)) :=
  (concreteLevels enumV id ps).map (labelsRow U)

theorem rowCount : (regionalRows U ps).length = ps.length+1 := by
  rw [regionalRows,List.length_map,← (concreteLevels_same enumV id ps).length_eq,levels_length]

theorem restricted_rows (U : Finset V) (ps : List (V → V)) :
    ((concreteLevels enumV id ps).map (Congestion.labels enumV)).flatMap
      (Levels.restricted (selection U) 3) = (regionalRows U ps).flatMap Levels.words := by
  rw [regionalRows,List.flatMap_map,List.flatMap_map]
  apply List.flatMap_congr
  intro P _
  rw [row_words,Levels.restricted,
    show Levels.singletons (Fintype.card ↥U) 3 = Levels.singletons U.card 3 by rw [Fintype.card_coe]]
  rfl

theorem restrictRows (data : TestTables G ps r w s.mem) (pos : 0 < N)
    (head : Bounds s U.card) (dest : s.regs 4 = .inl p)
    (indices : s.regs 5 = .inl q) (keys : s.regs 6 = .inl r) (table : s.regs 7 = .inl a)
    (stride : s.regs 12 = .inl N) (stop : s.regs 13 = .inl (r+(ps.length+1)*N))
    (dst : p+(ps.length+1)*(U.card+3) ≤ a) (lo : q+U.card ≤ p) (hi : a+N ≤ r)
    (input : OutputsSlice s.mem q (Network.vertices enumV U)) :
    ∃ t, ExecWithin w (Levels.restrictScan 3) s t ((ps.length+1)*(U.card*20+22)+2) ∧
      OutputsSlice t.mem p ((regionalRows U ps).flatMap Levels.words) ∧
      (∀ i, Protected i → i ≠ 4 → i ≠ 6 → t.regs i = s.regs i) ∧
      ∀ j, j < p ∨ p+(ps.length+1)*(U.card+3) ≤ j → j < a ∨ a+N ≤ j → t.mem j = s.mem j := by
  have sz := Fintype.card_coe U
  have len : ((concreteLevels enumV id ps).map (Congestion.labels enumV)).length = ps.length+1 := by
    rw [List.length_map,← (concreteLevels_same enumV id ps).length_eq,levels_length]
  have fit := data.fit
  have b : Bounds s (Fintype.card ↥U) := by rwa [sz]
  obtain ⟨t,go,out,keep,fr⟩ := Levels.restrictScan_spec (w := w) (h := 3)
    ((concreteLevels enumV id ps).map (Congestion.labels enumV)) pos b dest indices keys table
    stride (by rw [len]; exact stop) (by rw [len,sz]; exact dst) (by rwa [sz]) hi
    (by rw [len]; omega) (selection_keys U input) (by
      have := data.labels
      rw [Traversal.tests,List.flatMap_map] at this
      rw [List.flatMap_map]
      exact this)
  rw [len,sz] at go fr
  rw [restricted_rows] at out
  exact ⟨t,go,out,keep,fr⟩

end GraphAlgorithms.Congestion.Network.Regional

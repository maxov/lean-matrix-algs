import Algorithms.Graph.FairFlow.PruneOrder
import Algorithms.Matrix.Indexed.SelectedScan
import Algorithms.Matrix.Indexed.PackGroup

/-! The same label and capacity arrays serve every region at a fixed
hierarchy level. The region chooses its rows by its pending vertex list. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : Network V E) (A : Finset V) {q : ℕ} {s : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

def selection (A : Finset V) (i : Fin (Fintype.card ↥A)) := enumV (regionOrder A i)

theorem selection_keys (data : OutputsSlice s.mem q (vertices enumV A)) :
    Kernel.Indices s q (selection A) := by
  have eq : vertices enumV A =
      List.ofFn (fun i => Sum.inl (β := ℝ) (selection A i).val) := by
    rw [vertices,Stable.keys_eq]
    exact (RAMLib.Sequence.suborder_map (enumV).symm A (fun v => Sum.inl (enumV v).val)).symm
  rw [eq] at data
  exact fun j => by simpa using data j.val (by rw [List.length_ofFn]; exact j.isLt)

def pruneBatch (P : V → V) : Mark.Batch N :=
  ⟨labels enumV P,fun i => G.cut (block P (P ((enumV).symm i)))⟩

def tests (ps : List (V → V)) :=
  (concreteLevels enumV id ps).map (pruneBatch G)

theorem tests_length (ps : List (V → V)) : (tests G ps).length = ps.length+1 := by
  rw [tests,List.length_map,← (concreteLevels_same enumV id ps).length_eq,levels_length]

theorem tests_restrict (ps : List (V → V)) :
    (tests G ps).map (Mark.Batch.restrict (selection A)) =
      (concreteLevels enumV id ps).map (pruneRow G A) := by
  rw [tests,List.map_map]
  apply List.map_congr_left
  intro P _
  simp [Mark.Batch.restrict,pruneBatch,pruneRow,selection,labels,Function.comp_def]

theorem tests_result (ps : List (V → V)) (b : ℕ) (R : Finset V) :
    ((tests G ps).map (Mark.Batch.restrict (selection A))).foldl
      (Mark.Level.apply (COO.pack A (G.trimSupply A R) ∘ physical A) (pruneScale b))
      (selected A R ∘ physical A) = selected A (G.pruned ps b A R) ∘ physical A :=
  by rw [tests_restrict,prune_rows]

end GraphAlgorithms.Congestion.Network.Traversal

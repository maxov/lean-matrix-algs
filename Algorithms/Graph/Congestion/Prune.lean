import Algorithms.Graph.FairFlow.Theory.Dimensions
import Algorithms.Graph.Congestion.Theory.Select
import Algorithms.Graph.Congestion.Split
import Algorithms.Matrix.Indexed.MarkCompact

/-! One execution of all pruning tests for a region. The flag vector
starts at the sampled set and ends at the region used by the trim call. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical MatrixAlgorithms MatrixAlgorithms.Indexed
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (G : Network V E) (ps : List (V → V)) (b : ℕ) (A R : Finset V)

def pruneLevels := (levels id ps).map (Mark.level A id (fun Q x => G.cut (block Q x)))

def pruneScale (b : ℕ) := threshold (conductance b) (8*depth b)

theorem prune_pack :
    (G.pruneLevels ps A).foldl (Mark.Level.apply (COO.pack A (G.trimSupply A R)) (pruneScale b))
      (selected A R) = selected A (G.pruned ps b A R) := by
  funext i
  have eq (Q : V → V) (k : V) : A.filter (fun u => Q u = k) = block Q k ∩ A := by
    ext
    simp [and_comm]
  rw [pruneLevels,Mark.fold_at,G.pruned_eq,G.removed_local]
  simp only [Mark.exceeds,id_eq,eq,pruneScale,selected,COO.pack,mem_union,mem_filter,overfull,
    (A.equivFin.symm i).property,true_and]
  split_ifs <;> first | rfl | grind

def PruneRun (j : ℕ) :=
  let input := Mark.input (COO.pack A (G.trimSupply A R)) (selected A R) (pruneScale b)
    (G.pruneLevels ps A)
  Cslib.GenericRAM.ExecutesSlice (fairWidth b) (Mark.scan.program 18)
    (.initList (.inl 0) input) (vectorEnc.encode (List.ofFn (selected A (G.pruned ps b A R)))) j

variable {G ps b A}

theorem Input.prune_run (g : G.Input b) (len : ps.length ≤ b) (pos : 0 < A.card) :
    ∃ j, G.PruneRun ps b A R j ∧ j ≤ (b+1)*(50*G.regionSize A)+14 := by
  have card : A.card ≤ G.regionSize A := by have := G.induced_size A; omega
  have height : (G.pruneLevels ps A).length ≤ b+1 := by
    rw [pruneLevels,List.length_map,levels_length]
    omega
  have space : Mark.limit (G.pruneLevels ps A)+A.card < 2^fairWidth b := by
    apply (Mark.limit_le _).trans_lt
    apply lt_of_le_of_lt _ (g.room A)
    have le := Nat.mul_le_mul height (show 2*A.card+1 ≤ 3*G.regionSize A by omega)
    rw [add_mul,← mul_assoc b,mul_comm b 3,mul_assoc 3] at le
    rw [add_mul b]
    omega
  have run := Mark.scan_program (by unfold fairWidth; omega : 8 ≤ fairWidth b) space
    (COO.pack A (G.trimSupply A R)) (selected A R) (pruneScale b)
  rw [prune_pack] at run
  exact ⟨_,run,(Mark.time_le _ pos).trans (Nat.add_le_add_right
    (Nat.mul_le_mul height (Nat.mul_le_mul_left _ card)) _)⟩

end GraphAlgorithms.Congestion.Network

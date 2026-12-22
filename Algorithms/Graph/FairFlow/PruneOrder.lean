import Algorithms.Graph.FairFlow.ApplyLayers
import Algorithms.Graph.Congestion.Prune
import Algorithms.Graph.Congestion.Theory.Representatives
import Algorithms.Matrix.Indexed.MarkEquiv

/-! Pruning with the labels actually computed by suffix refinement.
Global keys identify groups. Local row positions index their totals. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] (G : Network V E)
    (A : Finset V)
local notation "enumV" => Fintype.equivFin V

def pruneRow (P : V → V) :=
  Mark.grouped (fun i => enumV (P (regionOrder A i)))
    (fun i => G.cut (block P (P (regionOrder A i))))

theorem pruneRow_equiv {P Q : V → V} (h : SamePartition P Q) :
    (pruneRow G A Q).EquivAt
      (Mark.level A id (fun R x => G.cut (block R x)) P) (physical A) := by
  apply Mark.grouped_equiv
  · intro i j
    simp [Mark.level,Indexed.compact,physical,h _ _]
  intro i
  simp [Mark.level,Indexed.compact,physical,COO.pack,h.block_eq]

theorem prune_rows (ps : List (V → V)) (b : ℕ) (R : Finset V) :
    ((concreteLevels enumV id ps).map (pruneRow G A)).foldl
      (Mark.Level.apply (COO.pack A (G.trimSupply A R) ∘ physical A) (pruneScale b))
      (selected A R ∘ physical A) = selected A (G.pruned ps b A R) ∘ physical A := by
  rw [← prune_pack]
  apply Mark.fold_equiv
  unfold pruneLevels
  have aux {ls rs : List (V → V)} (eq : List.Forall₂ SamePartition ls rs) :
      List.Forall₂ (fun x y => Mark.Level.EquivAt x y (physical A))
        (rs.map (pruneRow G A)) (ls.map (Mark.level A id (fun P x => G.cut (block P x)))) := by
    induction eq with
    | nil => exact .nil
    | cons h _ ih => exact .cons (pruneRow_equiv G A h) ih
  exact aux (concreteLevels_same enumV id ps)

end GraphAlgorithms.Congestion.Network.Traversal

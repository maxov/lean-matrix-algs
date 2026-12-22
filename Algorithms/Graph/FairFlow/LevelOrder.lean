import Algorithms.Graph.FairFlow.Theory.LevelTests
import Algorithms.Graph.Congestion.Theory.Representatives
import Algorithms.Matrix.Indexed.LevelRows
import Algorithms.Graph.FairFlow.Query

/-! Number hierarchy tests in level-major order so an owner label is
computed by adding the level offset to a vertex label. Neither the order
of a finite set nor a table of permutations is needed by the machine. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms MatrixAlgorithms.COO Indexed.Boundary

namespace LevelOrder
variable {V : Type} [Fintype V] [DecidableEq V]

def layers (ps : List (V → V)) : Layered (tests ps) (Fin ps.length) where
  level i := (order ps.length).symm (decode V ps.length i).1
  owner j v :=
    let k := order ps.length j
    some ((decode V ps.length).symm (k,ps.get k v))
  lookup := by
    intro j v i
    simp only [Option.some.injEq,Equiv.symm_apply_eq,tests,Function.comp_apply,testsAt,mem_block,
      Prod.ext_iff]
    grind

open MatrixAlgorithms.Indexed

def arrays (ps : List (V → V)) := ps.map (Congestion.labels (Fintype.equivFin V))

theorem ordinary_labels (ps : List (V → V)) (j : Fin ps.length) :
    Boundary.labels (Balance.ordinaryOwner (layers ps) ((order ps.length).symm j) ∘
      (Fintype.equivFin V).symm) =
      Levels.shift (Fintype.card V*j.val+1) (Congestion.labels (Fintype.equivFin V) (ps.get j)) := by
  unfold Boundary.labels Levels.shift
  apply congrArg (· ++ _)
  apply congrArg List.ofFn
  funext i
  simp only [Balance.ordinaryOwner,layers,Function.comp_apply,Equiv.apply_symm_apply,
    Option.map_some,key,← testNumber_succ,number,Congestion.labels,Nat.add_assoc]

theorem query_rows (ps : List (V → V)) :
    Balance.queryCells (layers ps) =
      Levels.blank (Fintype.card V) ps.length ++ Levels.rows 1 (arrays ps) := by
  have array : arrays ps =
      List.ofFn (fun j => Congestion.labels (Fintype.equivFin V) (ps.get j)) := by
    conv => lhs; rw [arrays,← List.ofFn_get ps,List.map_ofFn]
    rfl
  rw [array,Levels.rows_ofFn,Balance.queryCells,Balance.queryOwners,List.flatMap_cons,
    ← order_list,List.map_ofFn,List.flatMap_def,List.map_ofFn]
  congr 1
  · simp [Boundary.labels,Levels.blank,key,Fintype.card_option,Fintype.card_prod]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext j
  exact ordinary_labels ps j

end LevelOrder
end GraphAlgorithms.Congestion.Network

import Algorithms.Graph.FairFlow.Compiler
import Algorithms.Machine.Parameters.Exchange

/-! At a positive vertex count, the hierarchy layout can be computed
from the two dimensions and the measured scale. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Compiler
open MatrixAlgorithms RAMLib RAMLib.Parameters RAMLib.Algebraic Traversal Regional
variable {α : Type} {l : ℕ} {C : Context α l} {n m b : α → ℕ}
local notation "V" => (fun x => Fin (n x))
local notation "U" => (fun x => (Finset.univ : Finset (Fin (m x))))

structure Params (C : Context α l) (n m b : α → ℕ) : Prop where
  vertices : Word C n
  edges : Word C m
  scale : Word C b
  positive : ∀ x, 0 < n x

namespace Params
variable (a : Params C n m b)
include a

theorem rounds : Word C (fun x => gameRounds (b x) (confidence (b x) (b x))) := by
  have hb := a.scale
  unfold gameRounds confidence
  parameter_arith

theorem width : Word C (fun x => 2^(Extractor.width (V x) (↥(U x)))) := by
  simp only [Extractor.width,Fintype.card_coe,Finset.card_univ,Fintype.card_fin]
  have w := a.vertices.add a.edges
  exact (((Word.const 2).mul ((Word.const 1).add w.log2)).add (.const 18)).pow_two
    ((((Growth.Logarithmic.const 1).add w.poly.log).mul 2).add (.const 18))

theorem rows_word : Word C (fun x => rows (V x) (U x) (b x)) := by
  have hn := a.vertices
  have hm := a.edges
  have hb := a.scale
  have rg := a.rounds
  simp only [rows,table,rowsAt,Incidences.limit,directory,signBase,signCount,depth,
    Fintype.card_coe,Finset.card_univ,Fintype.card_fin,COO.width,COO.height,COO.weights,COO.columns]
  parameter_arith

theorem proposal_word : Word C (fun x => proposal (V x) (U x) (b x)) := by
  have hn := a.vertices
  have hm := a.edges
  have hb := a.scale
  simp only [proposal,proposalSpace,rowPitch,LevelOrder.pitch,LevelOrder.records,Balance.stride,
    Fintype.card_coe,Finset.card_univ,Fintype.card_fin]
  parameter_arith

theorem arena_word {g : α → ℕ} (hg : Word C g) :
    Word C (fun x => arena (V x) (U x) (b x) (g x)) := by
  have hn := a.vertices
  have hm := a.edges
  have hb := a.scale
  have rows := a.rows_word
  have rg := a.rounds
  simp only [arena,history,sideSpace,finishLimit,Traversal.bound,depth,
    Fintype.card_coe,Finset.card_univ,Fintype.card_fin]
  parameter_arith

theorem transfer_word {g : α → ℕ} (hg : Word C g) :
    Word C (fun x => transfer (V x) (U x) (g x)) := by
  have hn := a.vertices
  have hm := a.edges
  simp only [transfer,Fintype.card_coe,Finset.card_univ,Fintype.card_fin]
  parameter_arith

theorem matching_word : Word C (fun x => matching (V x) (U x) (b x)) :=
  (a.arena_word (a.transfer_word (.const 0))).sub (.const 3)

theorem prune_word : Word C (fun x => prune (V x) (U x) (b x)) := by
  refine a.arena_word (a.transfer_word (a.proposal_word.add ?_))
  have hn := a.vertices
  have hm := a.edges
  have hb := a.scale
  have hw := a.width
  simp only [forestSpace,forestRate,Fintype.card_coe,Finset.card_univ,Fintype.card_fin]
  parameter_arith

theorem limit_word : Word C (fun x => limit (V x) (U x) (b x)) := by
  have hn := a.vertices
  have hb := a.scale
  have bound := a.prune_word
  simp only [limit,testLimit,cutLimit,Fintype.card_fin]
  parameter_arith

end Params
end GraphAlgorithms.Congestion.Network.Compiler

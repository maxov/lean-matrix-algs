import Algorithms.Graph.FairFlow.Parameters.Forest

/-! Parameterized calls to the journaled forest extractor, including
the translation of its private memory accesses. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Compiler
open MatrixAlgorithms RAMLib RAMLib.Parameters RAMLib.Algebraic Traversal Regional
variable {α : Type} {l : ℕ} {C : Context α l} {n m b : α → ℕ}
local notation "V" => (fun x => Fin (n x))
local notation "U" => (fun x => (Finset.univ : Finset (Fin (m x))))
namespace Params
variable (a : Params C n m b)
include a
variable {p o q dst : α → ℕ}

theorem scan (hp : Word C p) (ho : Word C o) :
    Template C (fun x => scanMatch (V x) (↥(U x)) (p x) (o x)
      (1/(12*roundConductance (b x)))) := by
  have hn := a.vertices
  have hw := a.path
  have hb := a.scale
  have hk := a.scratch
  simp only [scanMatch,reopenMatch,openMatch,setFlowInputs,leafBase,nodeBase,
    Fintype.card_fin,roundConductance,depth]
  parameter_code <;> parameter_arith

theorem use (hp : Word C p) (hq : Word C q) (hd : Word C dst) :
    Template C (fun x => useForest (V x) (↥(U x)) (p x) (q x) (dst x)) := by
  have hn := a.vertices
  have hw := a.path
  have hk := a.scratch
  have logAt := (hp.add (.const 65)).add a.width
  have out := a.output
  refine .seq ?_ (.seq (exchange_call forestRegs hp hq hk _) ?_)
  · unfold bootForest
    parameter_code
    parameter_arith
  simp only [readForest,COO.Stream.fromAddresses,COO.Stream.readAddresses,leafBase,Fintype.card_fin]
  parameter_code <;> parameter_arith

theorem extraction_code : Template C (fun x => extraction (V x) (U x) (b x)) := by
  have hp := a.matching_word
  have ho := (hp.add (.const 3)).add a.proposal_word
  have hd := (a.arena_word (.const 0)).add (.const roundRegs.length)
  have call := a.use ho a.limit_word hd
  have header := a.seal_code (ho.add (.const 65))
  have read := a.scan hp ho
  simp only [extraction,useWorkspace,Record.withSaved,extractFlow,finishForest]
  parameter_code

end Params
end GraphAlgorithms.Congestion.Network.Compiler

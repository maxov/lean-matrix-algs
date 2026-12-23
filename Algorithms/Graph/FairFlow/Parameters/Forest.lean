import Algorithms.Graph.FairFlow.Parameters.Addresses

/-! Compute the offsets of the dynamic forest and serialize the
parameter-dependent header used by each sparse extraction. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Compiler
open MatrixAlgorithms RAMLib RAMLib.Parameters RAMLib.Algebraic Traversal Regional
variable {α : Type} {l : ℕ} {C : Context α l} {n m b : α → ℕ}
local notation "V" => (fun x => Fin (n x))
local notation "U" => (fun x => (Finset.univ : Finset (Fin (m x))))
open Extractor RAMLib.Sequence RAMLib.Algebraic.PathLookup

namespace Params
variable (a : Params C n m b)
include a

theorem path : Word C (fun x => pathWidth (V x)) := by
  have nz (x) := (a.positive x).ne'
  simp only [pathWidth,Fintype.card_fin,nz,↓reduceIte]
  exact a.vertices.bits

local macro "expand_forest" : tactic => `(tactic|
  simp only [initialLayout,Extractor.layout,Extractor.span,PathNode.limit,
    PathStore.endLinks,Layout.buffer,PathLookup.capacity,Sequence.splitCost,Sequence.Split.levelCost,PathNode.arena,
    Fintype.card_coe,Finset.card_univ,Fintype.card_fin])

theorem scratch : Word C (fun x => (initialLayout (V x) (↥(U x))).scratch) := by
  have hn := a.vertices
  have hm := a.edges
  have hw := a.path
  expand_forest
  parameter_arith

theorem output : Word C (fun x => (initialLayout (V x) (↥(U x))).output) := by
  have h := a.scratch
  have hn := a.vertices
  have eq (x) : (initialLayout (V x) (↥(U x))).output = (initialLayout (V x) (↥(U x))).scratch+1+n x+1+n x+1 := by
    simp only [initialLayout,Extractor.layout,Fintype.card_fin]
  simp only [eq]
  parameter_arith

theorem reserve {q : α → ℕ} (hq : Word C q) :
    Template C (fun x => reserveForest (V x) (↥(U x)) (q x)) := by
  have hn := a.vertices
  have hm := a.edges
  have hw := a.path
  unfold reserveForest initializeForest writeEmpty Record.pattern LayoutData.nodes LayoutData.start
  expand_forest
  parameter_code <;> parameter_arith

theorem seal_code {q : α → ℕ} (hq : Word C q) :
    Template C (fun x => sealInput (q x) (initialLayout (V x) (↥(U x))) (pathWidth (V x))) := by
  have hn := a.vertices
  have hm := a.edges
  have hw := a.path
  simp only [sealInput,adjust,sparseTemplate,args,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,Sum.elim_inl,id_eq,Record.Template.write,Record.Entry.compute]
  expand_forest
  parameter_code <;> parameter_arith

end Params
end GraphAlgorithms.Congestion.Network.Compiler

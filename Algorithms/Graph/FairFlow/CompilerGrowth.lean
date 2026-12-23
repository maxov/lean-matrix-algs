import Algorithms.Graph.FairFlow.Compiler
import Computation.RAM.Growth

/-!
# Address growth for the hierarchy compiler

The input edge count can exceed the number of positive edges. The former
locates the sign table. The latter sizes the sparse hierarchy and forest.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Compiler
open MatrixAlgorithms RAMLib.Growth Traversal Regional
variable {α : Type} {s b : α → ℕ} {V E : α → Type} [∀ x, Fintype (V x)]
    [∀ x, Fintype (E x)]

structure Sizes (s : α → ℕ) (V E : α → Type) [∀ x, Fintype (V x)] [∀ x, Fintype (E x)]
    (b : α → ℕ) : Prop where
  vertices : Polynomial s (fun x => Fintype.card (V x))
  edges : Polynomial s (fun x => Fintype.card (E x))
  scale : Polynomial s b

namespace Sizes
variable (h : Sizes s V E b) (edges : ∀ x, Finset (E x))
include h

theorem retained : Polynomial s (fun x => Fintype.card ↥(edges x)) :=
  h.edges.mono (fun _ => Fintype.card_le_of_injective _ Subtype.val_injective)

theorem width : Logarithmic s (fun x => Extractor.width (V x) ↥(edges x)) := by
  exact (((Logarithmic.const 1).add (h.vertices.add (h.retained edges)).log).mul 2).add
    (Logarithmic.const 18)

theorem scratch : Polynomial s (fun x => (initialLayout (V x) ↥(edges x)).scratch) := by
  refine (h.width edges).pow_two.mono fun x => ?_
  have room := Extractor.room (Fintype.equivFin (V x)).toEmbedding
    (Fintype.equivFin ↥(edges x)).toEmbedding
  let l := initialLayout (V x) ↥(edges x)
  have eq : l.output = l.scratch+1+Fintype.card (V x)+1+Fintype.card (V x)+1 := rfl
  change l.output + _ + 20 < _ at room
  change l.scratch ≤ _
  omega

local macro "bound_addresses" : tactic =>
  `(tactic| with_reducible repeat' first
    | assumption | apply Polynomial.const | apply Polynomial.add | apply Polynomial.mul
    | apply Polynomial.max | apply Polynomial.pow)

theorem row_base : Polynomial s (fun x => rows (V x) (edges x) (b x)) := by
  have := h.retained edges
  obtain ⟨hn,hm,hb⟩ := h
  simp only [rows,table,rowsAt,Incidences.limit,directory,signBase,signCount,depth,
    gameRounds,confidence,COO.width,COO.height,COO.weights,COO.columns]
  bound_addresses

theorem arena : Polynomial s (fun x => prune (V x) (edges x) (b x)) := by
  have hw := (h.width edges).pow_two
  have hr := h.row_base edges
  have he := h.retained edges
  obtain ⟨hn,hm,hb⟩ := h
  simp only [prune,region,transfer,proposal,Compiler.arena,history,proposalSpace,rowPitch,
    LevelOrder.pitch,LevelOrder.records,Balance.stride,forestSpace,forestRate,sideSpace,
    finishLimit,Traversal.bound,depth,gameRounds,confidence]
  bound_addresses

theorem space : Polynomial s (fun x => reserved (V x) (edges x) (b x)) := by
  have hp := h.arena edges
  have hl := h.scratch edges
  have he := h.retained edges
  obtain ⟨hn,hm,hb⟩ := h
  simp only [reserved,storage,limit,table,testLimit,cutLimit,signBase,signCount,depth,gameRounds,
    confidence,COO.width,COO.height,COO.weights,COO.columns]
  bound_addresses

end Sizes
end GraphAlgorithms.Congestion.Network.Compiler

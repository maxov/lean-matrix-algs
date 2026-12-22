import Algorithms.Graph.FairFlow.Theory.ReadNodes
import Algorithms.Graph.FairFlow.FairProgram

/-! Read the compact answer with the same indices that were used to
assemble the regional solver. The first part of the cut masks leaves,
and each flow entry belongs to the corresponding live edge of the scan. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open Finset Traversal MatrixAlgorithms Balance
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Network V E) (b : ℕ) (ps : List (V → V)) (U : Finset V)
    (c : Option Bool → V → ℝ) (nn : ∀ i v, v ∈ U → 0 ≤ c i v)

theorem cut_values (S : Finset ↥(retained U)) :
    let D := (S.map (vertices U).symm.toEmbedding).image Subtype.val
    List.ofFn (COO.flatten (indicator S)) =
      List.ofFn (fun i => indicator (leaves D) (regionOrder U i)) ++
        hubs.map (fun j => indicator D (.inr j)) := by
  intro D
  have val (v : ↥(retained U)) : indicator S (vertices U v) = indicator D v.val := by
    have mem : v.val ∈ D ↔ vertices U v ∈ S := by
      rw [mem_image]
      constructor
      · rintro ⟨w,h,eq⟩
        rw [← (Subtype.ext eq : w = v)]
        simpa using h
      intro h
      exact ⟨v,by simpa using h,rfl⟩
    simp [indicator,mem]
  have eq := read_nodes (U := U) (fun v => indicator S (vertices U v))
  simp only [Equiv.apply_symm_apply,val] at eq
  refine eq.trans ?_
  simp only [indicator,leaf,mem_leaves,hub]

local notation "ord" => Equiv.symm (Fintype.equivFin E)

theorem flow_values (f : ↥(live (G.attach U c nn).cap) → ℝ) :
    List.ofFn (COO.flatten f) =
      (edges G ord (regionOrder U) c nn).map
        ((G.attach U c nn).pad (f ∘ (arcs G c nn).symm)) := by
  have h := edges_spec G ord (regionOrder U) c nn
  rw [← h.read]
  simp only [pad_at,Function.comp_apply,arcs,edgeOrder,orderPerm,Equiv.symm_trans_apply,
    Equiv.symm_apply_apply]
  rfl

theorem output :
    let z := solve G b ps c nn (regionOrder U) (vertices U) (arcs G c nn)
    let a := G.candidate b ps U c nn
    List.ofFn (COO.flatten (indicator z.1)) =
        List.ofFn (fun i => indicator (leaves a.1) (regionOrder U i)) ++
          hubs.map (fun j => indicator a.1 (.inr j)) ∧
      List.ofFn (COO.flatten z.2) = (edges G ord (regionOrder U) c nn).map a.2 :=
  ⟨cut_values U _,flow_values G U c nn _⟩

end GraphAlgorithms.Congestion.Network.Regional

import Applications.Cut.Uniform.Cut.Theory.Reindex
import Applications.Cut.Uniform.SparseTests.Theory.Layout

/-! A change of vertex order leaves level and test identifiers intact. -/
noncomputable section
namespace UniformCut.SparseTests.Layout
open Sides
variable {n u : ℕ} {I L : Type} {is : List I} {ls : List L}
    {test : I → Side ℝ (List.finRange n)} {owner : L → Fin n → Option I}

theorem reindex (h : Layout (List.finRange n) is test ls owner) (a : Fin n ≃ Fin u) :
    Layout (List.finRange u) is (fun i => Reindex.side a (test i)) ls
      (fun l j => owner l (a.symm j)) := by
  obtain ⟨level,ok⟩ := h.parts
  refine ⟨h.ndI,h.allI,h.ndL,h.allL,level,?_⟩
  intro l j i
  obtain ⟨j,rfl⟩ := a.surjective j
  rw [Equiv.symm_apply_apply,Reindex.mem,ok]

end UniformCut.SparseTests.Layout

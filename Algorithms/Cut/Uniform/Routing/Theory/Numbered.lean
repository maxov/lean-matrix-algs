import Algorithms.Foundations.Sequence.Rank
import Algorithms.Cut.Uniform.Routing.Theory.Partitions
import Algorithms.Graph.Congestion.Theory.Separation

/-! Number the proper fibres of arbitrary stored partitions for the
finite-array pricing kernels. A separating family needs no extra row. -/
noncomputable section
namespace UniformCut.Routing.Partitions
open GraphAlgorithms.Congestion Sides
variable {V E : Type} [Fintype V] [DecidableEq V] (ps : List (V → V))
  {vs : List V} {es : List E}

abbrev countTests := Fintype.card (Index ps)

/-- Scan the label columns in stored order, row by row. -/
def keyOrder : (Fin ps.length × V) ≃ Fin (ps.length * Fintype.card V) :=
  (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFin V)).trans finProdFinEquiv

def numbering : Index ps ≃ Fin (countTests ps) :=
  RAMLib.Sequence.rankBefore.numbering (keyOrder ps) (valid ps)

def numbered (l : Fin ps.length) (v : V) :=
  (owner ps l v).map (numbering ps)

def sideAt (size : Fintype.card V = vs.length) :=
  test ps size ∘ (numbering ps).symm

theorem numbered_layout (size : Fintype.card V = vs.length) :
    SparseTests.Layout vs (List.finRange (countTests ps)) (sideAt ps size)
      (List.finRange ps.length) (numbered ps) := by
  obtain ⟨_,_,nd,all,level,parts⟩ := layout ps size
  let e := numbering ps
  refine ⟨List.nodup_finRange _,List.mem_finRange,nd,all,level ∘ e.symm,?_⟩
  intro l v i
  change (owner ps l v).map e = some i ↔ level (e.symm i) = l ∧ v ∈ (test ps size (e.symm i)).val
  rw [← parts]
  cases owner ps l v <;> simp [Equiv.eq_symm_apply]

variable [Fintype E] {G : Network V E} {K : ℝ}

theorem numbered_ne (h : G.Approximates ps K) (n : 2 ≤ Fintype.card V) :
    List.finRange (countTests ps) ≠ [] := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp n
  obtain ⟨x,y,hxy⟩ := exists_pair_ne V
  obtain ⟨P,mem,sep⟩ := h.separates hxy
  obtain ⟨l,rfl⟩ := List.mem_iff_get.mp mem
  let P := ps.get l
  have ok : valid ps (l,P x) := by
    refine ⟨⟨x,mem_block.mpr rfl⟩,fun full => sep ?_⟩
    exact (mem_block.mp (show y ∈ block P (P x) by rw [show block P (P x) = _ from full]; simp)).symm
  exact List.ne_nil_of_mem (List.mem_finRange ((numbering ps) ⟨_,ok⟩))

theorem numbered_routes [DecidableEq E] (size : Fintype.card V = vs.length)
    (g : Graph vs es G.src G.dst) (h : G.Approximates ps K) :
    Routing.Routes vs es G.cap G.src G.dst (sideAt ps size) K := by
  intro d zero pass
  apply routes ps size g K h.routes d zero
  intro i
  simpa only [sideAt,Function.comp_apply,Equiv.symm_apply_apply] using
    pass (numbering ps i)

end UniformCut.Routing.Partitions

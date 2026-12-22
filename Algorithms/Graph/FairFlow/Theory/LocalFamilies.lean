import Algorithms.Graph.Congestion.Theory.Representatives
import Algorithms.Graph.FairFlow.Theory.Correct

/-! Use one test per local name per level. Empty and repeated tests
are harmless. Every hub remains a singleton at every level. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset RAMLib.Sequence
variable {V E I J : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {G : Network V E} {K : ℝ} {C : I → Finset V} {D : J → Finset V}

theorem Controls.cover (h : G.Controls C K) (cover : ∀ i, ∃ j, C i = D j) :
    G.Controls D K := by
  intro d bal tests
  apply h d bal
  intro i
  obtain ⟨j,eq⟩ := cover i
  rw [eq]
  exact tests j

namespace Regional
variable {U : Finset V} {k : ℕ} (o : Fin k ≃ ↥U) (P : V → V)

def localName (i : Fin k) := lastMatch (fun j => P (o j)) i

def label (v : ↥(retained U)) : ↥(retained U) :=
  match v with
  | ⟨.inl x,h⟩ =>
    let i := o.symm ⟨x,by simpa [retained] using h⟩
    ⟨.inl (o (localName o P i)),by simp [retained]⟩
  | ⟨.inr i,_⟩ => hub U i

def leaf (v : U) : ↥(retained U) := ⟨.inl v,by simp [retained]⟩

omit [Fintype V] in
theorem leaf_eq (x y : U) :
    label o P (leaf x) = label o P (leaf y) ↔ P x = P y := by
  simp [label,leaf,localName]

omit [Fintype V] in
theorem hub_block (i : Option Bool) :
    block (label o P) (hub U i) =
      ({Sum.inr i} : Finset (V ⊕ Option Bool)).subtype (· ∈ retained U) := by
  ext ⟨v|j,h⟩ <;> simp [label,hub]

theorem leaf_block {Q : V → V} (same : SamePartition Q P) (x : U) :
    block (label o P) (label o P (leaf x)) =
      ((block Q (Q x) ∩ U).disjSum (∅ : Finset (Option Bool))).subtype (· ∈ retained U) := by
  ext ⟨v|i,h⟩
  · have hv : v ∈ U := by simpa [retained] using h
    rw [mem_block]
    change label o P (leaf ⟨v,hv⟩) = _ ↔ _
    rw [leaf_eq]
    simp [hv,same _ _]
  simp [leaf,label,hub]

def rows (ps : List (V → V)) (i : Fin ps.length × ↥(retained U)) :=
  block (label o (ps.get i.1)) i.2

theorem cover {ps qs : List (V → V)} (len : 0 < ps.length) (eq : List.Forall₂ SamePartition ps qs)
    (S : ↥(family U ps)) : ∃ j, S.val = rows o qs j := by
  have h := mem_erase.mp S.property
  obtain ⟨i,_,hi⟩ := mem_image.mp h.2
  obtain ⟨v,hv⟩ := ne_empty_iff_nonempty.mp h.1
  rw [← hi] at hv ⊢
  rcases i with i|⟨l,x⟩
  · exact ⟨(⟨0,by rwa [← eq.length_eq]⟩,hub U i),(hub_block ..).symm⟩
  change v ∈ ((block (ps.get l) x ∩ U).disjSum (∅ : Finset (Option Bool))).subtype
    (· ∈ retained U) at hv
  rcases v with ⟨v|i,m⟩
  · have ins : v ∈ U := by simpa [retained] using m
    have hx : ps.get l v = x := by simpa [ins] using hv
    let y : U := ⟨v,ins⟩
    let j := l.cast eq.length_eq
    have same : SamePartition (ps.get l) (qs.get j) := eq.get l.isLt j.isLt
    refine ⟨(j,label o (qs.get j) (leaf y)),?_⟩
    rw [← hx]
    exact (leaf_block o _ same y).symm
  simp at hv

theorem controls {ps : List (V → V)} {c : Option Bool → V → ℝ}
    {nn : ∀ i v, v ∈ U → 0 ≤ c i v} {N : ℕ}
    (h : G.Ready U c nn ps K N) :
    (G.compact U c nn).Controls (rows o (concreteLevels (Fintype.equivFin V) id ps)) K :=
  h.compact_family.controls.cover
    (cover o (by rw [levels_length]; omega) (concreteLevels_same _ _ _))

end Regional
end GraphAlgorithms.Congestion.Network

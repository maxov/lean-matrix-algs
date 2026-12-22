import Algorithms.Foundations.Sequence.BlockLabels
import Algorithms.Graph.Congestion.Theory.Trial

/-! Emit one write per vertex when its recursive region is finalized.
Leaves use their first vertex as a representative. No table of global
names is needed when returning from the two recursive calls. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset RAMLib.Sequence Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
  (G : Network V E) (ps : List (V → V)) (b k : ℕ)
  (order : Finset V → List V)

theorem trim_subset {A R : Finset V} (sub : R ⊆ A) : G.trim ps b A R ⊆ A := by
  unfold trim
  split
  · unfold trimAt
    apply union_subset _ (inter_subset_right.trans sdiff_subset)
    rw [pruned_eq]
    exact union_subset sub inter_subset_right
  exact sub


/-- The order inherited by a recursive region from the input vertex array. -/
def vertexOrder (A : Finset V) : List V :=
  (List.ofFn (Fintype.equivFin V).symm).filter (· ∈ A)

theorem vertexOrder_perm (A : Finset V) : (vertexOrder A).Perm A.toList := by
  have nd := List.nodup_ofFn.mpr (Fintype.equivFin V).symm.injective
  apply (List.perm_ext_iff_of_nodup (nd.filter _) (nodup_toList _)).mpr
  intro x
  simp [List.mem_ofFn,Equiv.symm_apply_eq]

theorem vertexOrder_filter {A B : Finset V} (sub : B ⊆ A) :
    (vertexOrder A).filter (· ∈ B) = vertexOrder B := by
  rw [vertexOrder,vertexOrder,List.filter_filter]
  congr 1
  funext x
  by_cases h : x ∈ B
  · simp [h,sub h]
  simp [h]

def leafLabels : (n : ℕ) → Finset V → (Fin n → Draw V b k) → BlockLabels V
  | 0,A,_ => .leaf (order A)
  | n+1,A,t =>
    if G.weight (last id ps) A = 0 then .leaf (order A)
    else
      let B := G.trim ps b A (G.sample ps b k A (t 0))
      let l := leafLabels n B (Fin.tail t)
      let r := if G.reduced (last id ps) A (A \ B) 2 then
        leafLabels n (A \ B) (Fin.tail t) else .leaf (order (A \ B))
      .join B l r

structure Names (A : Finset V) (P : V → V) (l : BlockLabels V) : Prop extends l.Covers A where
  same : ∀ x ∈ A, ∀ y ∈ A, P x = P y ↔ l.name x = l.name y

omit [DecidableEq V] [Fintype V] in
theorem Names.flat {A : Finset V} {xs : List V} (ok : xs.Perm A.toList) :
    Names A Congestion.flat (.leaf xs) := by
  refine ⟨BlockLabels.leaf_covers ok,fun x hx y _ => iff_of_true (flat_eq _ _) ?_⟩
  exact BlockLabels.leaf_eq (ok.mem_iff.mpr (mem_toList.mpr hx))

omit [Fintype V] in
theorem Names.join {A B : Finset V} {L R : V → V} {l r : BlockLabels V}
    (sub : B ⊆ A) (left : Names B L l) (right : Names (A \ B) R r) :
    Names A (joinParts B L R) (.join B l r) := by
  refine ⟨left.toCovers.join right.toCovers sub,fun x hx y hy => ?_⟩
  rw [join_eq,left.toCovers.join_eq right.toCovers hx hy]
  by_cases f : x ∈ B <;> by_cases g : y ∈ B <;> simp [f,g]
  · exact left.same _ f _ g
  exact right.same _ (mem_sdiff.mpr ⟨hx,f⟩) _ (mem_sdiff.mpr ⟨hy,g⟩)

theorem leafLabels_spec (ok : ∀ A, (order A).Perm A.toList) (n : ℕ) (A : Finset V)
    (t : Fin n → Draw V b k) :
    Names A (G.trial ps b k n A t).1 (G.leafLabels ps b k order n A t) := by
  induction n generalizing A with
  | zero => exact Names.flat (ok A)
  | succ n ih =>
    rw [trial,leafLabels]
    split
    · exact Names.flat (ok A)
    let B := G.trim ps b A (G.sample ps b k A (t 0))
    have sub : B ⊆ A := G.trim_subset ps b sdiff_subset
    have left := ih B (Fin.tail t)
    dsimp only
    rw [assemble]
    split
    · exact Names.join sub left (ih (A \ B) (Fin.tail t))
    exact Names.join sub left (Names.flat (ok _))

theorem leafLabels_root (ok : ∀ A, (order A).Perm A.toList) (t : Fin (depth b) → Draw V b k) :
    let l := G.leafLabels ps b k order (depth b) univ t
    l.Covers univ ∧ l.writes.length = Fintype.card V ∧
      SamePartition (G.trial ps b k (depth b) univ t).1 l.name := by
  have h := G.leafLabels_spec ps b k order ok (depth b) univ t
  exact ⟨h.toCovers,h.toCovers.length.trans card_univ,
    fun x y => h.same x (mem_univ _) y (mem_univ _)⟩

end GraphAlgorithms.Congestion.Network

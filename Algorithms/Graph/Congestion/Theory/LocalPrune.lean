import Algorithms.Graph.Congestion.Theory.Supply
import Algorithms.Matrix.Sparse.Theory.Scatter

/-! A local implementation of source pruning. Since ancestors are
visited first, a test is already contained in the source or disjoint
from it. Original supplies therefore suffice for all comparisons. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (G : Network V E)

omit [Fintype V] in
theorem prune_step_eq (w : V → ℝ) (K : ℝ) (D C : Finset V) (h : Nested D C) :
    G.pruneStep w K D C =
      D ∪ (if K * G.cut C < ∑ v ∈ C, w v then C else ∅) := by
  unfold pruneStep
  rcases h with sub|dis
  · split_ifs <;> simp [union_eq_left.mpr sub]
  have z : C \ D = C := sdiff_eq_self_of_disjoint dis.symm
  rw [outstanding,z,disjoint_iff_inter_eq_empty.mp dis,
    show G.cut ∅ = 0 by simp [cut,cross],add_zero]
  split_ifs <;> simp <;> linarith

omit [Fintype V] in
theorem prune_fold (w : V → ℝ) (K : ℝ) {cs : List (Finset V)}
    (ord : cs.Pairwise Nested) (D : Finset V) (prev : ∀ C ∈ cs, Nested D C) (v : V) :
    v ∈ cs.foldl (G.pruneStep w K) D ↔
      v ∈ D ∨ ∃ C ∈ cs, v ∈ C ∧ K*G.cut C < ∑ u ∈ C, w u := by
  induction cs generalizing D with
  | nil => simp
  | cons C cs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    have next : ∀ S ∈ cs, Nested (G.pruneStep w K D C) S := by
      intro S hs
      have a := prev S (by simp [hs])
      unfold pruneStep
      split
      · exact a
      rcases a with sub|d
      · exact .inl (sub.trans subset_union_left)
      rcases head S hs with sub|e
      · exact .inl (sub.trans subset_union_right)
      exact .inr (disjoint_union_left.mpr ⟨d,e⟩)
    rw [List.foldl_cons,ih tail _ next,G.prune_step_eq w K D C (prev C (by simp))]
    split <;> simp_all only [mem_union,notMem_empty,List.mem_cons,or_false] <;> grind

theorem prune_at (w : V → ℝ) (K : ℝ) (ps : List (V → V)) (v : V) :
    v ∈ G.prune w K (levels id ps) ↔
      ∃ Q ∈ levels id ps, K*G.cut (block Q (Q v)) < ∑ u ∈ block Q (Q v), w u := by
  rw [prune,G.prune_fold w K (clusters_nested _ _) ∅ (by
    intro C _
    exact .inr (by simp))]
  simp only [notMem_empty,false_or,mem_clusters]
  constructor
  · rintro ⟨_,⟨Q,h,x,rfl⟩,m,le⟩
    rw [← mem_block.mp m] at le
    exact ⟨Q,h,le⟩
  rintro ⟨Q,h,le⟩
  exact ⟨_,⟨Q,h,Q v,rfl⟩,by simp,le⟩

/-- Lookup table for one level. Only vertices of A contribute.
Each retained vertex looks up one record at that level. -/
def overfull (A R : Finset V) (K : ℝ) (Q : V → V) (x : V) :=
  K*G.cut (block Q x) < ∑ v ∈ block Q x ∩ A, G.trimSupply A R v

theorem removed_local (A R : Finset V) (φ κ : ℝ) (ps : List (V → V)) :
    G.removed A R φ κ (levels id ps) = A.filter fun v =>
      ∃ Q ∈ levels id ps, G.overfull A R (threshold φ κ) Q (Q v) := by
  have eq (S : Finset V) : ∑ v ∈ S ∩ A, G.trimSupply A R v = ∑ v ∈ S, G.trimSupply A R v := by
    apply sum_subset inter_subset_left
    intro v hv no
    have a : v ∉ A := fun h => no (mem_inter.mpr ⟨hv,h⟩)
    simp [trimSupply,a]
  ext v
  simp only [removed,mem_inter,prune_at,mem_filter,overfull,eq,and_comm]

/-- One scatter and one pass over the vertices per partition.
The input capacity table is shared across all regions at that stage. -/
def pruneMeter (A : Finset V) (w : V → ℝ) (K : ℝ)
    (capacity : (V → V) → V → ℝ) : List (V → V) → Finset V × ℕ
  | [] => (∅,0)
  | Q :: qs =>
    let (marked,n) := pruneMeter A w K capacity qs
    let sums := MatrixAlgorithms.COO.scatter A.toList Q w
    (A.filter (fun v => v ∈ marked ∨ K * capacity Q (Q v) < sums.1 (Q v)),
      n+sums.2+A.card)

omit [Fintype E] in
theorem pruneMeter_spec (A : Finset V) (w : V → ℝ) (K : ℝ)
    (capacity : (V → V) → V → ℝ) (qs : List (V → V)) :
    pruneMeter A w K capacity qs =
      (A.filter (fun v => ∃ Q ∈ qs, K * capacity Q (Q v) < ∑ u ∈ block Q (Q v) ∩ A, w u),
        qs.length*(2*A.card)) := by
  induction qs with
  | nil => simp [pruneMeter]
  | cons Q qs ih =>
    have eq (k : V) : A.filter (fun u => Q u = k) = block Q k ∩ A := by
      ext
      simp [and_comm]
    rw [pruneMeter,ih]
    apply Prod.ext
    · ext v
      simp only [mem_filter,MatrixAlgorithms.COO.scatter_finset,eq,List.mem_cons]
      grind
    simp [MatrixAlgorithms.COO.scatter_cost,Nat.succ_mul]
    omega

def pruneScan (ps : List (V → V)) (A R : Finset V) (φ κ : ℝ) :=
  pruneMeter A (G.trimSupply A R) (threshold φ κ)
    (fun Q x => G.cut (block Q x)) (levels id ps)

theorem pruneScan_spec (ps : List (V → V)) (A R : Finset V) (φ κ : ℝ) :
    G.pruneScan ps A R φ κ =
      (G.removed A R φ κ (levels id ps),(ps.length+1)*(2*A.card)) := by
  rw [pruneScan,pruneMeter_spec,levels_length,G.removed_local]
  rfl

end GraphAlgorithms.Congestion.Network

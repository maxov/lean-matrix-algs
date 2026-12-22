import Algorithms.Foundations.Sequence.ScanBuckets
import Algorithms.Graph.Congestion.Theory.IncidenceOrder

/-! Read ordinary edges once in source order, including loops.
Filtering out rows that contribute no records preserves the stream. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset RAMLib.Sequence
variable {V E : Type} [DecidableEq V] {m : ℕ} (G : Network V E) (order : Fin m ≃ E)

def sourceScan (xs : List V) := (xs.flatMap (Incidences.lists G order)).filterMap Sum.getLeft?

theorem sourceScan_unique {xs : List V} (nd : xs.Nodup) : (G.sourceScan order xs).Nodup := by
  apply List.Nodup.filterMap _ (Buckets.Stores.scan_nodup (Incidences.adjacency order G) nd)
  rintro (a|a) (b|b) j <;> simp [Sum.getLeft?]
  grind

theorem mem_sourceScan (xs : List V) (e : E) : e ∈ G.sourceScan order xs ↔ G.src e ∈ xs := by
  rw [sourceScan,List.mem_filterMap]
  simp only [Incidences.lists,Buckets.Stores.mem_scan (Incidences.adjacency order G),true_and]
  constructor
  · rintro ⟨(i|i),h,eq⟩
    · cases eq
      exact h
    contradiction
  exact fun h => ⟨.inl e,h,rfl⟩

theorem sourceScan_filter (xs : List V) (A : Finset V) (keep : E → Bool)
    (inside : ∀ e, keep e → G.src e ∈ A) :
    (G.sourceScan order xs).filter keep =
      (G.sourceScan order (xs.filter (· ∈ A))).filter keep := by
  have cons (x : V) (ys : List V) : G.sourceScan order (x::ys) =
      G.sourceScan order [x] ++ G.sourceScan order ys := by simp [sourceScan]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cons,List.filter_append,ih]
    by_cases mem : x ∈ A
    · simp only [List.filter_cons,mem,decide_true,ite_true,cons x (xs.filter _),List.filter_append]
    have empty : (G.sourceScan order [x]).filter keep = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro e he yes
      have eq : G.src e = x := List.mem_singleton.mp ((G.mem_sourceScan order _ e).mp he)
      exact mem (eq ▸ inside e yes)
    simp [mem,empty]

end GraphAlgorithms.Congestion.Network

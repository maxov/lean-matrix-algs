import Algorithms.Graph.Connectivity.Theory.Threshold
import Algorithms.Foundations.Arithmetic.Bisection
import Algorithms.Matrix.Order.Theory.Measured

/-! The maximum connectivity threshold and a witnessing cut by measured
merge sort and logarithmically many single-source searches. Equal weights
stay together because a search uses a strict capacity comparison. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset RAMLib MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (G : Network V E)

def sortedWeights (es : List E) :=
  sortMeter (fun x y : ℝ => decide (y ≤ x)) (es.length.log2+1) (es.map G.cap)

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem sortedWeights_spec (es : List E) :
    (G.sortedWeights es).1.Perm (es.map G.cap) ∧
    (G.sortedWeights es).1.Pairwise (· ≥ ·) ∧
    (G.sortedWeights es).2 ≤ es.length * (es.length.log2+1) := by
  have h := sortMeter_spec (fun x y : ℝ => decide (y ≤ x)) (es.length.log2+1)
    (es.map G.cap) (by rw [List.length_map]; exact Nat.lt_log2_self.le)
  unfold sortedWeights
  rw [h.1]
  refine ⟨List.mergeSort_perm ..,?_,by simpa using h.2⟩
  simpa only [decide_eq_true_eq,ge_iff_le] using
    List.pairwise_mergeSort (le := fun x y : ℝ => decide (y ≤ x))
      (by intro a b c; simp; exact fun x y => y.trans x)
      (by intro a b; simp; exact le_total b a) (es.map G.cap)

def thresholdTest (r : V) (xs : List ℝ) (i : ℕ) :=
  decide (G.componentAbove r (xs[i]?.getD 0) = univ)

def bottleneck (es : List E) (r : V) :=
  let xs := (G.sortedWeights es).1
  let i := bisect (G.thresholdTest r xs) (es.length.log2+1) 0 es.length
  let t := xs[i]?.getD 0
  (t,G.componentAbove r t)

structure Bottleneck (t : ℝ) (S : Finset V) : Prop where
  positive : 0 < t
  nonempty : S.Nonempty
  proper : S ≠ univ
  upper : ∀ e, ¬ (G.src e ∈ S ↔ G.dst e ∈ S) → G.cap e ≤ t
  connected : ∀ p : V → Prop, (∀ e, t ≤ G.cap e → (p (G.src e) ↔ p (G.dst e))) →
    ∀ v w, p v ↔ p w

theorem bottleneck_spec (es : List E) (r : V) (all : ∀ e, e ∈ es)
    (n : 2 ≤ Fintype.card V) (pos : ∀ e, 0 < G.cap e)
    (conn : ∀ p : V → Prop, (∀ e, p (G.src e) ↔ p (G.dst e)) → ∀ v, p v → ∀ w, p w) :
    G.Bottleneck (G.bottleneck es r).1 (G.bottleneck es r).2 := by
  let xs := (G.sortedWeights es).1
  obtain ⟨perm,sorted,_⟩ := G.sortedWeights_spec es
  have len : xs.length = es.length := perm.length_eq.trans (List.length_map _)
  have mem (e : E) : G.cap e ∈ xs := perm.mem_iff.mpr (List.mem_map_of_mem (all e))
  obtain ⟨v,ne⟩ := Fintype.exists_ne_of_one_lt_card n r
  have last : G.thresholdTest r xs es.length = true := by
    rw [thresholdTest,List.getElem?_eq_none len.le,Option.getD_none,decide_eq_true_eq]
    obtain ⟨root,closed,_⟩ := G.componentAbove_spec r 0
    exact eq_univ_of_forall (conn _ (fun e => closed e (pos e)) r root)
  have nonzero : 0 < es.length := by
    by_contra! zero
    exact ne (conn (· = r) (fun e => by have := List.length_pos_of_mem (all e); omega) r rfl v)
  have start : 0 < xs.length := by omega
  have first : G.thresholdTest r xs 0 = false := by
    rw [thresholdTest,List.getElem?_eq_getElem start,Option.getD_some,decide_eq_false_iff_not]
    intro full
    have top (e : E) : G.cap e ≤ xs[0] := by
      obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp (mem e)
      rw [← h]
      by_cases eq : j = 0
      · subst j; exact le_rfl
      exact List.pairwise_iff_getElem.mp sorted 0 j start hj (by omega)
    have same := (G.componentAbove_spec r xs[0]).2.2 (· = r)
      (fun e h => ((top e).not_gt h).elim) v (by rw [full]; simp)
    exact ne (same.mp rfl)
  let i := bisect (G.thresholdTest r xs) (es.length.log2+1) 0 es.length
  obtain ⟨_,lt,left,right⟩ := bisect_spec first last nonzero
    (k := es.length.log2+1) (by rw [Nat.sub_zero]; exact Nat.lt_log2_self.le)
  have hi : i < xs.length := lt.trans_eq len.symm
  change G.thresholdTest r xs i = false at left
  change G.thresholdTest r xs (i+1) = true at right
  rw [thresholdTest,List.getElem?_eq_getElem hi,Option.getD_some,decide_eq_false_iff_not] at left
  rw [thresholdTest,decide_eq_true_eq] at right
  change G.Bottleneck (xs[i]?.getD 0) (G.componentAbove r (xs[i]?.getD 0))
  rw [List.getElem?_eq_getElem hi,Option.getD_some]
  obtain ⟨seed,closed,_⟩ := G.componentAbove_spec r xs[i]
  refine ⟨?_,⟨r,seed⟩,left,fun e cross => le_of_not_gt (fun h => cross (closed e h)),?_⟩
  · obtain ⟨e,_,eq⟩ := List.mem_map.mp (perm.mem_iff.mp (List.getElem_mem hi))
    exact eq ▸ pos e
  intro p stable x y
  have gap (e : E) (above : xs[i+1]?.getD 0 < G.cap e) : xs[i] ≤ G.cap e := by
    obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp (mem e)
    rw [← h] at above ⊢
    rcases lt_trichotomy j i with less|eq|more
    · exact List.pairwise_iff_getElem.mp sorted j i hj hi less
    · subst j; exact le_rfl
    have next : i+1 < xs.length := by omega
    rw [List.getElem?_eq_getElem next,Option.getD_some] at above
    by_cases eq : j = i+1
    · subst j; exact (lt_irrefl _ above).elim
    exact (above.not_ge (List.pairwise_iff_getElem.mp sorted (i+1) j next hj (by omega))).elim
  have same := (G.componentAbove_spec r (xs[i+1]?.getD 0)).2.2 p
    (fun e h => stable e (gap e h))
  rw [right] at same
  exact (same x (mem_univ _)).symm.trans (same y (mem_univ _))

end GraphAlgorithms.Congestion.Network

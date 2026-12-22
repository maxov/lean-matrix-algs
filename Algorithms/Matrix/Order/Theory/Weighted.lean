import Algorithms.Matrix.Order.Theory.Measured
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Weighted order statistics on a finite set. The scan stops at the
first key whose cumulative weight reaches the target. Its meter counts
comparisons in sorting and records consumed in scanning. -/
noncomputable section
namespace MatrixAlgorithms.Order
open Finset
variable {V : Type} (p w : V → ℝ)

def reach : List V → ℝ → ℝ × ℕ
  | [],_ => (0,0)
  | u :: us,t =>
    if t ≤ w u then (p u,1) else
      let (a,n) := reach us (t-w u)
      (a,n+1)

theorem reach_visits (xs : List V) (t : ℝ) : (reach p w xs t).2 ≤ xs.length := by
  induction xs generalizing t with
  | nil => simp [reach]
  | cons u us ih =>
    rw [reach,List.length_cons]
    split
    · simp
    exact Nat.succ_le_succ (ih _)

variable [DecidableEq V]

theorem reach_strict {xs : List V} {t : ℝ} (nd : xs.Nodup)
    (sorted : xs.Pairwise (fun x y => p x ≤ p y))
    (nn : ∀ v ∈ xs, 0 ≤ w v) (pos : 0 < t) (fit : t ≤ ∑ v ∈ xs.toFinset, w v) :
    let a := (reach p w xs t).1
    (∃ v ∈ xs, p v = a) ∧
    (∑ v ∈ xs.toFinset with p v < a, w v) < t ∧
    t ≤ ∑ v ∈ xs.toFinset with p v ≤ a, w v := by
  induction xs generalizing t with
  | nil => simp at fit; linarith
  | cons u us ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨lo,sorted⟩ := List.pairwise_cons.mp sorted
    have fresh : u ∉ us.toFinset := by simpa using ne
    have nn' : ∀ v ∈ us, 0 ≤ w v := fun v hv => nn v (List.mem_cons_of_mem _ hv)
    rw [List.toFinset_cons,sum_insert fresh] at fit
    rw [reach]
    split
    next h =>
      refine ⟨⟨u,by simp,rfl⟩,?_,?_⟩
      · have z : (u :: us).toFinset.filter (fun v => p v < p u) = ∅ := by
          ext v
          simp only [mem_filter,List.mem_toFinset,List.mem_cons,notMem_empty,iff_false]
          rintro ⟨rfl|m,lt⟩
          · exact lt_irrefl _ lt
          exact lt.not_ge (lo _ m)
        rw [z,sum_empty]
        exact pos
      exact h.trans (single_le_sum (fun v hv => nn v (List.mem_toFinset.mp (mem_filter.mp hv).1))
        (show u ∈ (u :: us).toFinset.filter (fun v => p v ≤ p u) by simp))
    next h =>
      obtain ⟨⟨v,m,eq⟩,small,big⟩ := ih nd sorted nn' (sub_pos.mpr (not_le.mp h))
        (by linarith)
      have le := (lo v m).trans_eq eq
      refine ⟨⟨v,List.mem_cons_of_mem _ m,eq⟩,?_,?_⟩
      · simp only [List.toFinset_cons,sum_filter,sum_insert fresh] at small ⊢
        split <;> linarith [nn u (by simp)]
      simp only [List.toFinset_cons,sum_filter,sum_insert fresh,ite_eq_left le] at big ⊢
      linarith

theorem reach_spec {xs : List V} {t : ℝ} (nd : xs.Nodup)
    (sorted : xs.Pairwise (fun x y => p x ≤ p y))
    (nn : ∀ v ∈ xs, 0 ≤ w v) (pos : 0 < t) (fit : t ≤ ∑ v ∈ xs.toFinset, w v) :
    let a := (reach p w xs t).1
    (∃ v ∈ xs, p v = a) ∧
    (∑ v ∈ xs.toFinset with p v < a, w v) ≤ t ∧
    t ≤ ∑ v ∈ xs.toFinset with p v ≤ a, w v := by
  obtain ⟨mem,lt,le⟩ := reach_strict p w nd sorted nn pos fit
  exact ⟨mem,lt.le,le⟩

def orderDepth (n : ℕ) := n.log2+1

theorem sorted_enum (A : Finset V) (R : V → V → Prop) [DecidableRel R]
    (trans : ∀ i j k, R i j → R j k → R i k) (total : ∀ i j, R i j ∨ R j i) :
    let xs := A.toList.mergeSort (fun i j => decide (R i j))
    xs.Pairwise R ∧ xs.toFinset = A ∧ xs.Nodup := by
  let cmp := fun i j => decide (R i j)
  refine ⟨?_,by ext; simp,(List.mergeSort_perm _ _).nodup_iff.mpr A.nodup_toList⟩
  simpa [cmp] using List.pairwise_mergeSort (le := cmp)
    (by simp only [cmp,decide_eq_true_eq]; exact trans)
    (by simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]; exact total) A.toList

def quantile (A : Finset V) (t : ℝ) : ℝ × ℕ :=
  let s := sortMeter (fun u v => decide (p u ≤ p v)) (orderDepth A.card) A.toList
  let r := reach p w s.1 t
  (r.1,s.2+r.2)

theorem quantile_strict (A : Finset V) (t : ℝ) (nn : ∀ v ∈ A, 0 ≤ w v)
    (pos : 0 < t) (fit : t ≤ ∑ v ∈ A, w v) :
    let (a,n) := quantile p w A t
    (∑ v ∈ A with p v < a, w v) < t ∧
    t ≤ (∑ v ∈ A with p v ≤ a, w v) ∧ n ≤ A.card * (orderDepth A.card + 1) := by
  let cmp := fun u v => decide (p u ≤ p v)
  let xs := A.toList.mergeSort cmp
  obtain ⟨sorted,same,nodup⟩ := sorted_enum A (fun i j => p i ≤ p j)
    (fun _ _ _ => le_trans) (fun _ _ => le_total _ _)
  have good := reach_strict p w nodup sorted (fun v hv => nn v (by simpa [xs] using hv))
    pos (by rwa [same])
  rw [same] at good
  obtain ⟨eq,ub⟩ := sortMeter_spec cmp (orderDepth A.card) A.toList
    (by rw [length_toList]; exact Nat.lt_log2_self.le)
  rw [length_toList] at ub
  unfold quantile
  simp only [← show cmp = (fun u v => decide (p u ≤ p v)) from rfl,eq]
  refine ⟨good.2.1,good.2.2,?_⟩
  rw [Nat.mul_succ]
  exact Nat.add_le_add ub (by simpa [xs] using reach_visits p w xs t)

theorem quantile_spec (A : Finset V) (t : ℝ) (nn : ∀ v ∈ A, 0 ≤ w v)
    (pos : 0 < t) (fit : t ≤ ∑ v ∈ A, w v) :
    let (a,n) := quantile p w A t
    (∑ v ∈ A with p v < a, w v) ≤ t ∧
    t ≤ (∑ v ∈ A with p v ≤ a, w v) ∧ n ≤ A.card * (orderDepth A.card + 1) := by
  obtain ⟨lt,le,work⟩ := quantile_strict p w A t nn pos fit
  exact ⟨lt.le,le,work⟩

theorem quantile_of_crossing {A : Finset V} {t a : ℝ}
    (nn : ∀ v ∈ A, 0 ≤ w v) (pos : 0 < t) (fit : t ≤ ∑ v ∈ A, w v)
    (lt : (∑ v ∈ A with p v < a, w v) < t) (le : t ≤ ∑ v ∈ A with p v ≤ a, w v) :
    a = (quantile p w A t).1 := by
  obtain ⟨lt',le',_⟩ := quantile_strict p w A t nn pos fit
  have step (x y : ℝ) (h : x < y) :
      (∑ v ∈ A with p v ≤ x, w v) ≤ ∑ v ∈ A with p v < y, w v :=
    sum_le_sum_of_subset_of_nonneg (fun v hv =>
      mem_filter.mpr ⟨(mem_filter.mp hv).1,lt_of_le_of_lt (mem_filter.mp hv).2 h⟩)
      (fun v hv _ => nn v (mem_filter.mp hv).1)
  exact le_antisymm (le_of_not_gt fun h => lt.not_ge (le'.trans (step _ _ h)))
    (le_of_not_gt fun h => lt'.not_ge (le.trans (step _ _ h)))

/-- The first key to reach a positive target is independent of the order
of tied records, including ties of zero weight. -/
theorem reach_quantile {A : Finset V} {t : ℝ} {xs : List V}
    (nd : xs.Nodup) (same : xs.toFinset = A)
    (sorted : xs.Pairwise (fun x y => p x ≤ p y))
    (nn : ∀ v ∈ A, 0 ≤ w v) (pos : 0 < t) (fit : t ≤ ∑ v ∈ A, w v) :
    (reach p w xs t).1 = (quantile p w A t).1 := by
  subst A
  obtain ⟨_,lt,le⟩ := reach_strict p w nd sorted (fun v h => nn v (List.mem_toFinset.mpr h)) pos fit
  exact quantile_of_crossing p w nn pos fit lt le

end MatrixAlgorithms.Order

import Algorithms.Matrix.Order.Theory.Weighted
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-! Fractional knapsack with a budget. The algorithm takes a common
fraction of all ties at the cutoff. Its threshold certifies optimality
and can be used as a dual variable by a separation algorithm. -/
noncomputable section
namespace MatrixAlgorithms.Order
open Finset

variable {I : Type} [DecidableEq I] (A : Finset I) (p w : I → ℝ) (b : ℝ)

structure Allocation (I : Type) where
  price : ℝ
  take : I → ℝ
  comparisons : ℕ

def allocate : Allocation I :=
  let q := quantile (fun i => -p i) w A b
  let a := if b ≤ ∑ i ∈ A, w i then max 0 (-q.1) else 0
  let l := ∑ i ∈ A with a < p i, w i
  let u := ∑ i ∈ A with a ≤ p i, w i
  let f := if u ≤ b then 1 else (b-l)/(u-l)
  ⟨a,fun i => if a < p i then 1 else if p i < a then 0 else f,q.2⟩

structure Optimal (z : Allocation I) : Prop where
  nonneg : 0 ≤ z.price
  range : ∀ i, 0 ≤ z.take i ∧ z.take i ≤ 1
  full : ∀ i, z.price < p i → z.take i = 1
  empty : ∀ i, p i < z.price → z.take i = 0
  feasible : (∑ i ∈ A, w i * z.take i) ≤ b
  tight : z.price * (∑ i ∈ A, w i * z.take i) = z.price * b

theorem allocate_spec (pos : 0 < b) (nn : ∀ i ∈ A, 0 ≤ w i) :
    Optimal A p w b (allocate A p w b) ∧
    (allocate A p w b).comparisons ≤ A.card * (orderDepth A.card + 1) := by
  let q := quantile (fun i => -p i) w A b
  let a := if b ≤ ∑ i ∈ A, w i then max 0 (-q.1) else 0
  let l := ∑ i ∈ A with a < p i, w i
  let u := ∑ i ∈ A with a ≤ p i, w i
  let f := if u ≤ b then 1 else (b-l)/(u-l)
  let x := fun i => if a < p i then (1:ℝ) else if p i < a then 0 else f
  have ap : 0 ≤ a := by unfold a; split; exact le_max_left _ _; exact le_rfl
  have bounds : l ≤ b ∧ (0 < a → b ≤ u) ∧ q.2 ≤ A.card * (orderDepth A.card+1) := by
    by_cases fit : b ≤ ∑ i ∈ A, w i
    · obtain ⟨lo,hi,work⟩ := quantile_spec (fun i => -p i) w A b nn pos fit
      have cut : a = max 0 (-q.1) := ite_eq_left fit
      refine ⟨le_trans ?_ lo,fun hp => hi.trans ?_,work⟩
      · apply sum_le_sum_of_subset_of_nonneg
        · intro i m
          obtain ⟨m,h⟩ := mem_filter.mp m
          exact mem_filter.mpr ⟨m,show -p i < q.1 by
            linarith [show -q.1 ≤ a by rw [cut]; exact le_max_right _ _]⟩
        exact fun i m _ => nn i (mem_filter.mp m).1
      apply sum_le_sum_of_subset_of_nonneg
      · intro i m
        obtain ⟨m,h⟩ := mem_filter.mp m
        change -p i ≤ q.1 at h
        have neg : 0 < -q.1 := by rw [cut,lt_max_iff] at hp; exact hp.resolve_left (lt_irrefl _)
        exact mem_filter.mpr ⟨m,by rw [cut]; exact max_le (by linarith) (by linarith)⟩
      exact fun i m _ => nn i (mem_filter.mp m).1
    have az : a = 0 := ite_eq_right fit
    refine ⟨le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i hi _ => nn i hi))
      (not_le.mp fit).le,by simp [az],?_⟩
    let cmp := fun i j => decide (-p i ≤ -p j)
    let xs := sortMeter cmp (orderDepth A.card) A.toList
    obtain ⟨eq,le⟩ := sortMeter_spec cmp (orderDepth A.card) A.toList
      (by rw [length_toList]; exact Nat.lt_log2_self.le)
    have len : xs.1.length = A.card := by simp [xs,eq]
    have count := reach_visits (fun i => -p i) w xs.1 b
    rw [len] at count
    rw [length_toList] at le
    rw [Nat.mul_succ]
    exact Nat.add_le_add le count
  obtain ⟨lo,hi,work⟩ := bounds
  have fr : 0 ≤ f ∧ f ≤ 1 := by
    unfold f
    split
    · exact ⟨zero_le_one,le_rfl⟩
    have lt : 0 < u-l := by linarith
    exact ⟨div_nonneg (by linarith) lt.le,(div_le_one lt).mpr (by linarith)⟩
  have total : (∑ i ∈ A, w i * x i) = l + (u-l)*f := by
    unfold l u
    simp only [sum_filter,← sum_sub_distrib,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases lt_trichotomy a (p i) with h|h|h
    · simp [x,h,h.le]
    · simp [x,h]
    simp [x,h,h.not_gt,h.not_ge]
  have bill : (∑ i ∈ A, w i * x i) ≤ b ∧ a * (∑ i ∈ A, w i * x i) = a*b := by
    rw [total]
    unfold f
    split
    next h =>
      rw [mul_one,add_sub_cancel]
      refine ⟨h,?_⟩
      rcases ap.eq_or_lt with z|gt
      · rw [← z,zero_mul,zero_mul]
      rw [h.antisymm (hi gt)]
    next h =>
      rw [mul_div_cancel₀ _ (show u-l ≠ 0 by linarith),add_sub_cancel]
      exact ⟨le_rfl,rfl⟩
  refine ⟨⟨ap,?_,?_,?_,bill.1,bill.2⟩,work⟩
  · intro i
    change 0 ≤ x i ∧ x i ≤ 1
    unfold x
    split_ifs <;> first | exact fr | norm_num
  · intro i h
    exact ite_eq_left h
  intro i h
  change p i < a at h
  change x i = 0
  simp [x,h,h.not_gt]

variable {A p w b} {z : Allocation I}
omit [DecidableEq I] in
theorem Optimal.strict_mass (h : Optimal A p w b z) (nn : ∀ i ∈ A, 0 ≤ w i) :
    (∑ i ∈ A with z.price < p i, w i) ≤ b := by
  apply le_trans _ h.feasible
  rw [sum_filter]
  apply sum_le_sum
  intro i hi
  split
  next lt => rw [h.full i lt,mul_one]
  exact mul_nonneg (nn i hi) (h.range i).1

omit [DecidableEq I] in
theorem Optimal.maximize (h : Optimal A p w b z) (nn : ∀ i ∈ A, 0 ≤ w i)
    (y : I → ℝ) (box : ∀ i ∈ A, 0 ≤ y i ∧ y i ≤ 1)
    (bound : (∑ i ∈ A, w i * y i) ≤ b) :
    (∑ i ∈ A, p i * (w i * y i)) ≤ ∑ i ∈ A, p i * (w i * z.take i) := by
  have cmp (i : I) (hi : i ∈ A) :
      p i * (w i * y i) - z.price * (w i * y i) ≤
      p i * (w i * z.take i) - z.price * (w i * z.take i) := by
    rw [← sub_mul,← sub_mul]
    rcases lt_trichotomy z.price (p i) with lt|eq|gt
    · rw [h.full i lt]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (box i hi).2 (nn i hi))
        (sub_nonneg.mpr lt.le)
    · simp [eq]
    rw [h.empty i gt]
    exact mul_le_mul_of_nonpos_left (mul_le_mul_of_nonneg_left (box i hi).1 (nn i hi))
      (sub_nonpos.mpr gt.le)
  have agg := sum_le_sum cmp
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,h.tight] at agg
  linarith [mul_le_mul_of_nonneg_left bound h.nonneg]

end MatrixAlgorithms.Order

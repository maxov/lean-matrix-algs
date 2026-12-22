import Algorithms.Matrix.Order.Theory.Weighted
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Summation by parts as a search procedure. A balanced signed
measure with negative first moment has negative mass on a strict
upper level set. Scan once in decreasing order without splitting ties. -/
noncomputable section
namespace MatrixAlgorithms.Order
open Finset
variable {I : Type} (p d : I → ℝ)

def prefixLength : List I → ℝ → ℕ
  | [],_ => 0
  | [_],_ => 1
  | x::y::xs,a =>
    let b := a + d x
    if p y < p x ∧ b < 0 then 1 else prefixLength (y::xs) b + 1

theorem prefixLength_le (xs : List I) (a : ℝ) : prefixLength p d xs a ≤ xs.length := by
  induction xs generalizing a with
  | nil => simp [prefixLength]
  | cons x xs ih =>
    cases xs with
    | nil => simp [prefixLength]
    | cons y ys =>
      rw [prefixLength,List.length_cons]
      dsimp only
      split
      · exact Nat.succ_pos _
      exact Nat.succ_le_succ (ih _)

variable [DecidableEq I]

theorem prefixLength_spec (x : I) (xs : List I) (a : ℝ)
    (nd : (x::xs).Nodup) (sorted : (x::xs).Pairwise (fun u v => p v ≤ p u))
    (bal : a + ∑ i ∈ (x::xs).toFinset, d i = 0)
    (neg : p x * a + ∑ i ∈ (x::xs).toFinset, p i * d i < 0) :
    let U := ((x::xs).take (prefixLength p d (x::xs) a)).toFinset
    a + (∑ i ∈ U, d i) < 0 ∧ ∀ i ∈ U, ∀ j ∈ (x::xs), j ∉ U → p j < p i := by
  induction xs generalizing x a with
  | nil =>
    simp at bal neg
    rw [← mul_add,bal,mul_zero] at neg
    exact (lt_irrefl _ neg).elim
  | cons y ys ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨hi,tailOrder⟩ := List.pairwise_cons.mp sorted
    have fr : x ∉ (y::ys).toFinset := by simpa only [List.mem_toFinset] using fresh
    rw [List.toFinset_cons,sum_insert fr,← add_assoc] at bal
    rw [List.toFinset_cons,sum_insert fr,← add_assoc,← mul_add] at neg
    let b := a+d x
    have order : p y ≤ p x := hi y (by simp)
    rw [prefixLength]
    dsimp only
    split
    next h =>
      simp only [List.take_succ_cons,List.take_zero,List.toFinset_cons,List.toFinset_nil,
        insert_empty_eq,sum_singleton,mem_singleton,List.mem_cons]
      refine ⟨h.2,?_⟩
      rintro _ rfl j (rfl|rfl|hj) ne
      · contradiction
      · exact h.1
      have js : p j ≤ p y := (List.pairwise_cons.mp tailOrder).1 j hj
      exact js.trans_lt h.1
    next h =>
      have le : p y*b ≤ p x*b := by
        rcases order.eq_or_lt with eq|lt
        · rw [eq]
        exact mul_le_mul_of_nonneg_right order (not_lt.mp fun e => h ⟨lt,e⟩)
      have n := lt_of_le_of_lt (add_le_add_left le _) neg
      obtain ⟨lt,sep⟩ := ih y b nd tailOrder bal n
      let T := ((y::ys).take (prefixLength p d (y::ys) b)).toFinset
      have sub : ∀ i ∈ T, i ∈ (y::ys) :=
        fun _ m => List.mem_of_mem_take (List.mem_toFinset.mp m)
      have free : x ∉ T := fun m => fresh (sub _ m)
      rw [List.take_succ_cons,List.toFinset_cons]
      change a + (∑ i ∈ insert x T, d i) < 0 ∧ _
      rw [sum_insert free,← add_assoc]
      refine ⟨lt,?_⟩
      intro i mi j mj no
      have ne : j ≠ x := fun eq => no (mem_insert.mpr (.inl eq))
      have nj : j ∉ T := fun m => no (mem_insert.mpr (.inr m))
      have jt := (List.mem_cons.mp mj).resolve_left ne
      rcases mem_insert.mp mi with eq|m
      · subst i
        have first : y ∈ T := by
          simp only [T,List.mem_toFinset]
          cases ys with
          | nil => simp [prefixLength]
          | cons z zs => rw [prefixLength]; dsimp; split <;> simp
        exact (sep y first j jt nj).trans_le order
      exact sep i m j jt nj

def negativePrefix (A : Finset I) : Finset I × ℕ :=
  let s := sortMeter (fun u v => decide (p v ≤ p u)) (orderDepth A.card) A.toList
  let k := prefixLength p d s.1 0
  ((s.1.take k).toFinset,s.2+k)

theorem negativePrefix_spec (A : Finset I) (bal : ∑ i ∈ A, d i = 0)
    (neg : ∑ i ∈ A, p i * d i < 0) :
    let (U,n) := negativePrefix p d A
    (∑ i ∈ U, d i) < 0 ∧ (∀ i ∈ U, ∀ j ∈ A, j ∉ U → p j < p i) ∧
      n ≤ A.card * (orderDepth A.card + 1) := by
  let cmp := fun i j => decide (p j ≤ p i)
  let xs := A.toList.mergeSort cmp
  obtain ⟨sorted,same,nd⟩ := sorted_enum A (fun i j => p j ≤ p i)
    (fun _ _ _ a b => b.trans a) (fun _ _ => le_total _ _)
  change xs.Pairwise (fun i j => p j ≤ p i) at sorted
  change xs.toFinset = A at same
  change xs.Nodup at nd
  have len : xs.length = A.card := by simp [xs]
  obtain ⟨eq,le⟩ := sortMeter_spec cmp (orderDepth A.card) A.toList
    (by rw [length_toList]; exact Nat.lt_log2_self.le)
  rw [length_toList] at le
  unfold negativePrefix
  simp only [← show cmp = (fun i j => decide (p j ≤ p i)) from rfl,eq]
  have aux : let U := (xs.take (prefixLength p d xs 0)).toFinset
             (∑ i ∈ U, d i) < 0 ∧ ∀ i ∈ U, ∀ j ∈ A, j ∉ U → p j < p i := by
    rw [← same] at bal neg ⊢
    generalize xs = l at nd sorted bal neg ⊢
    cases l with
    | nil => simp at neg
    | cons x l =>
      have ans := prefixLength_spec p d x l 0 nd sorted (by simpa using bal) (by simpa using neg)
      exact ⟨by simpa using ans.1,fun i m j hj => ans.2 i m j (List.mem_toFinset.mp hj)⟩
  refine ⟨aux.1,aux.2,?_⟩
  rw [Nat.mul_succ]
  exact Nat.add_le_add le ((prefixLength_le p d xs 0).trans_eq len)

end MatrixAlgorithms.Order

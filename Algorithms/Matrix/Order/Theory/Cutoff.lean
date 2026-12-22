import Algorithms.Matrix.Order.Theory.Prefix

/-! The first negative prefix ending between levels is independent
of the order within a level. Its last key suffices to recover the
whole set. If no such prefix exists the scan selects all entries. -/
noncomputable section
namespace MatrixAlgorithms.Order
open Finset
variable {I : Type} (p d : I → ℝ)

def cutoff : List I → ℝ → ℝ → ℝ
  | [],c,_ => c
  | x::xs,c,a =>
    if p x < c ∧ a < 0 then c else cutoff xs (p x) (a+d x)

theorem cutoff_map {J : Type} (f : J → I) (xs : List J) (c a : ℝ) :
    cutoff p d (xs.map f) c a = cutoff (p ∘ f) (d ∘ f) xs c a := by
  induction xs generalizing c a with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,cutoff,cutoff,ih]; rfl

structure FirstLevel (A : Finset I) (a c z : ℝ) : Prop where
  endAt : (∀ i ∈ A, z ≤ p i) ∨ a + (∑ i ∈ A with z ≤ p i, d i) < 0
  earlier : ∀ y, z < y → (y ≤ c ∨ 0 ≤ a) → 0 ≤ a + ∑ i ∈ A with y ≤ p i, d i

variable [DecidableEq I] {p d} {xs : List I}

omit [DecidableEq I] in
theorem cutoff_le {c z : ℝ} (le : c ≤ z) (bound : ∀ i ∈ xs, p i ≤ z) (a : ℝ) :
    cutoff p d xs c a ≤ z := by
  induction xs generalizing c a with
  | nil => exact le
  | cons x xs ih =>
    rw [cutoff]
    split
    · exact le
    exact ih (bound x (.head _)) (fun i hi => bound i (.tail _ hi)) _

theorem cutoff_first (nd : xs.Nodup) (sorted : xs.Pairwise (fun i j => p j ≤ p i))
    (c a : ℝ) : FirstLevel p d xs.toFinset a c (cutoff p d xs c a) := by
  induction xs generalizing c a with
  | nil => exact ⟨by simp,fun _ lt h => by simp; exact h.resolve_left lt.not_ge⟩
  | cons x xs ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨bound,sorted⟩ := List.pairwise_cons.mp sorted
    have free : x ∉ xs.toFinset := by simpa using off
    have high (i : I) (hi : i ∈ (x::xs).toFinset) : p i ≤ p x := by
      rcases List.mem_cons.mp (List.mem_toFinset.mp hi) with rfl|h
      · exact le_rfl
      exact bound i h
    have empty (y : ℝ) (lt : p x < y) : (∑ i ∈ (x::xs).toFinset with y ≤ p i, d i) = 0 := by
      apply sum_eq_zero
      intro i m
      obtain ⟨h,ge⟩ := mem_filter.mp m
      exact (lt.not_ge (ge.trans (high i h))).elim
    have add (y : ℝ) (le : y ≤ p x) :
        a + (∑ i ∈ (x::xs).toFinset with y ≤ p i, d i) =
          a+d x + (∑ i ∈ xs.toFinset with y ≤ p i, d i) := by
      rw [List.toFinset_cons,sum_filter,sum_insert free,ite_eq_left le,← add_assoc,sum_filter]
    rw [cutoff]
    split
    next yes =>
      exact ⟨.inr (by rw [empty c yes.1,add_zero]; exact yes.2),
        fun y lt h => (h.elim lt.not_ge yes.2.not_ge).elim⟩
    next no =>
      have tail := ih nd sorted (p x) (a+d x)
      have le := cutoff_le (d := d) le_rfl bound (a+d x)
      constructor
      · rcases tail.endAt with all|neg
        · left
          intro i hi
          rcases List.mem_cons.mp (List.mem_toFinset.mp hi) with rfl|m
          · exact le
          exact all i (List.mem_toFinset.mpr m)
        exact .inr (by rw [add _ le]; exact neg)
      intro y lt h
      rcases le_or_gt y (p x) with lo|gt
      · rw [add _ lo]
        exact tail.earlier y lt (.inl lo)
      rw [empty _ gt,add_zero]
      exact h.elim (fun le => not_lt.mp (fun neg => no ⟨gt.trans_le le,neg⟩)) id


omit [DecidableEq I] in
theorem FirstLevel.unique {A : Finset I} {x y c e : ℝ}
    (h : FirstLevel p d A 0 c x) (k : FirstLevel p d A 0 e y) :
    A.filter (fun i => x ≤ p i) = A.filter (fun i => y ≤ p i) := by
  have sub {x y c e : ℝ} (h : FirstLevel p d A 0 c x) (k : FirstLevel p d A 0 e y) :
      A.filter (fun i => x ≤ p i) ⊆ A.filter (fun i => y ≤ p i) := by
    intro i hi
    obtain ⟨m,le⟩ := mem_filter.mp hi
    rcases le_or_gt y x with small|large
    · exact mem_filter.mpr ⟨m,small.trans le⟩
    rcases k.endAt with all|neg
    · exact mem_filter.mpr ⟨m,all _ m⟩
    exact (neg.not_ge (h.earlier y large (.inr le_rfl))).elim
  exact Subset.antisymm (sub h k) (sub k h)

theorem cutoff_take (x : I) (xs : List I) (a : ℝ)
    (sorted : (x::xs).Pairwise (fun i j => p j ≤ p i)) :
    let z := cutoff p d xs (p x) (a+d x)
    ((x::xs).take (prefixLength p d (x::xs) a)).toFinset =
      (x::xs).toFinset.filter (fun i => z ≤ p i) := by
  induction xs generalizing x a with
  | nil => ext i; simp [cutoff,prefixLength]; grind
  | cons y ys ih =>
    obtain ⟨bound,sorted⟩ := List.pairwise_cons.mp sorted
    dsimp only
    rw [prefixLength,cutoff]
    dsimp only
    split
    next done =>
      have low (i : I) (m : i ∈ y::ys) : ¬ p x ≤ p i := by
        have le : p i ≤ p y := by
          rcases List.mem_cons.mp m with rfl|hi
          · exact le_rfl
          exact (List.pairwise_cons.mp sorted).1 i hi
        exact (le.trans_lt done.1).not_ge
      rw [List.toFinset_cons,filter_insert,ite_eq_left le_rfl,show
        ((y::ys).toFinset.filter (fun i => p x ≤ p i)) = ∅ by
          ext; simp only [mem_filter,List.mem_toFinset,notMem_empty,iff_false]
          exact fun h => low _ h.1 h.2]
      simp
    next no =>
      have le := cutoff_le (d := d) (bound y (.head _))
        (fun i m => bound i (.tail _ m)) (a+d x+d y)
      rw [List.take_succ_cons,List.toFinset_cons,ih _ _ sorted]
      conv_rhs => rw [List.toFinset_cons,filter_insert,ite_eq_left le]

theorem cutoff_prefix (nd : xs.Nodup) (sorted : xs.Pairwise (fun i j => p j ≤ p i))
    {A : Finset I} (all : xs.toFinset = A) :
    A.filter (fun i => cutoff p d xs 0 0 ≤ p i) = (negativePrefix p d A).1 := by
  let cmp := fun u v => decide (p v ≤ p u)
  let ys := A.toList.mergeSort cmp
  obtain ⟨sorted',same,nd'⟩ := sorted_enum A (fun i j => p j ≤ p i)
    (fun _ _ _ a b => b.trans a) (fun _ _ => le_total _ _)
  change ys.Pairwise (fun i j => p j ≤ p i) at sorted'
  change ys.toFinset = A at same
  change ys.Nodup at nd'
  have a := cutoff_first (d := d) nd sorted 0 0
  have b := cutoff_first (d := d) nd' sorted' 0 0
  rw [all] at a
  rw [same] at b
  rw [a.unique b,negativePrefix]
  have eq := (sortMeter_spec cmp (orderDepth A.card) A.toList
    (by rw [length_toList]; exact Nat.lt_log2_self.le)).1
  change _ = ((sortMeter cmp _ _).1.take (prefixLength p d (sortMeter cmp _ _).1 0)).toFinset
  rw [eq]
  change _ = (ys.take (prefixLength p d ys 0)).toFinset
  rw [← same]
  generalize ys = l at sorted' ⊢
  cases l with
  | nil => simp
  | cons y l =>
    rw [cutoff,ite_eq_right (by simp)]
    exact (cutoff_take _ _ _ sorted').symm

theorem cutoff_equiv [Fintype I] {n : ℕ} (p d : I → ℝ) (e : Fin n ≃ I)
    (sorted : Monotone ((-p) ∘ e)) (i : I) :
    -p i ≤ -cutoff p d (List.ofFn e) 0 0 ↔ i ∈ (negativePrefix p d univ).1 := by
  have nd : (List.ofFn e).Nodup := by
    rw [List.Nodup,List.pairwise_ofFn]
    exact fun _ _ lt => e.injective.ne lt.ne
  have ordered : (List.ofFn e).Pairwise (fun i j => p j ≤ p i) :=
    List.pairwise_ofFn.mpr (fun _ _ lt => neg_le_neg_iff.mp (sorted lt.le))
  have all : (List.ofFn e).toFinset = univ := by
    ext j
    simp [List.mem_ofFn,e.surjective j]
  rw [← cutoff_prefix nd ordered all]
  simp

end MatrixAlgorithms.Order

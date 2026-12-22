import Mathlib.Data.List.Sort

/-! Comparison counts for merge sort, shared by graph algorithms,
projection medians and sparsest-cut sweep schedules. -/
namespace MatrixAlgorithms.Order
variable {α : Type}

/-- Merge using one comparison whenever both inputs are nonempty. -/
def mergeMeter (le : α → α → Bool) (xs ys : List α) : List α × ℕ :=
  match xs,ys with
  | [],l => (l,0)
  | l,[] => (l,0)
  | x::xs,y::ys =>
    if le x y then
      let a := mergeMeter le xs (y::ys)
      (x::a.1,a.2+1)
    else
      let a := mergeMeter le (x::xs) ys
      (y::a.1,a.2+1)

theorem mergeMeter_spec (le : α → α → Bool) (xs ys : List α) :
    (mergeMeter le xs ys).1 = List.merge xs ys le ∧
      (mergeMeter le xs ys).2 ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [mergeMeter]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeMeter]
    | cons y ys jh =>
      rw [mergeMeter,List.cons_merge_cons]
      split
      · have h := ih (y::ys)
        simp only [h.1,true_and,List.length_cons]
        simp only [List.length_cons] at h
        omega
      · simp only [jh.1,true_and,List.length_cons]
        simp only [List.length_cons] at jh
        omega

/-- Instrumented merge sort. The depth is any integer d with n ≤ 2^d.
    The second return value counts all key comparisons. -/
def sortMeter (le : α → α → Bool) : ℕ → List α → List α × ℕ
  | 0, xs => (xs,0)
  | _+1, [] => ([],0)
  | _+1, [x] => ([x],0)
  | d+1, x::y::xs =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::xs,rfl⟩
    let a := sortMeter le d lr.1
    let b := sortMeter le d lr.2
    let c := mergeMeter le a.1 b.1
    (c.1,a.2+b.2+c.2)

theorem sortMeter_spec (le : α → α → Bool) (d : ℕ) (xs : List α) (enough : xs.length ≤ 2^d) :
    (sortMeter le d xs).1 = xs.mergeSort le ∧
      (sortMeter le d xs).2 ≤ xs.length * d := by
  induction d generalizing xs with
  | zero =>
    match xs with
    | [] => simp [sortMeter]
    | [x] => simp [sortMeter]
    | x::y::xs => simp only [List.length_cons,Nat.pow_zero] at enough; omega
  | succ d ih =>
    match xs with
    | [] => simp [sortMeter]
    | [x] => simp [sortMeter]
    | x::y::xs =>
      let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::xs,rfl⟩
      have left := lr.1.2
      have right := lr.2.2
      rw [Nat.pow_succ] at enough
      have sizes : lr.1.val.length + lr.2.val.length = (x::y::xs).length := by omega
      have a := ih lr.1.val (by omega)
      have b := ih lr.2.val (by omega)
      have c := mergeMeter_spec le (sortMeter le d lr.1.val).1 (sortMeter le d lr.2.val).1
      rw [sortMeter,List.mergeSort]
      constructor
      · exact c.1.trans (by rw [a.1,b.1])
      · have mc := c.2
        rw [show (sortMeter le d lr.1.val).1.length = lr.1.val.length by rw [a.1,List.length_mergeSort],
            show (sortMeter le d lr.2.val).1.length = lr.2.val.length by rw [b.1,List.length_mergeSort],sizes] at mc
        have sum := Nat.add_le_add (Nat.add_le_add a.2 b.2) mc
        rw [← Nat.add_mul,sizes,← Nat.mul_succ] at sum
        exact sum

end MatrixAlgorithms.Order

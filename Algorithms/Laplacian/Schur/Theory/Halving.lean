import Algorithms.Laplacian.Schur.Theory.Spokes
import Algorithms.Laplacian.Schur.Theory.Executable

/-!
# Constructing recursive Schur chains

Always retain the first half of the coordinates. Use vertex zero as a
hub and trim the matrix before eliminating the others. With internal
error 1/3, the interval [1,2] expands to [2/3,8/3]. The exact Chebyshev
criterion for that interval first succeeds at step two. Thus an internal
query makes two calls to a system of half the dimension or smaller.
-/
namespace GraphAlgorithms.Schur.Halving
open Matrix MatrixAlgorithms MatrixAlgorithms.Chebyshev
open MatrixAlgorithms.Chebyshev.Rational (Target)
open GraphAlgorithms.Schur.Rational
variable {n : ℕ}

def order (n : ℕ) := (List.finRange n).filter (fun i => decide (n/2 ≤ i.val))

theorem survives (i : Fin n) : i ∉ order n ↔ i.val < n/2 := by
  simp [order]

def keep (n : ℕ) : Fin (n/2) ≃ {i : Fin n // i ∉ order n} where
  toFun i := ⟨⟨i.val,by omega⟩,(survives _).mpr i.isLt⟩
  invFun j := ⟨j.val.val,(survives _).mp j.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def lower (n : ℕ) : ℚ := if n < 2 then 1 else 2/3
def upper (n : ℕ) : ℚ := if n < 2 then 1 else 8/3

def goal (n : ℕ) (ε : ℚ) (pos : 0 < ε) : Target :=
  ⟨lower n,upper n,ε,by unfold lower; split <;> norm_num,
    by by_cases e : n < 2 <;> norm_num [lower,upper,e],pos⟩

def inner (n : ℕ) := goal n (1/3) (by norm_num)

theorem count (n : ℕ) : (inner n).index = if n < 2 then 1 else 2 := by
  unfold Target.index
  split
  · next h =>
    apply stopIndex_eq
    · norm_num [inner,goal,lower,upper,h,Chebyshev.weight]
    intro i hi
    interval_cases i
    norm_num [inner,goal,lower,upper,h,Chebyshev.weight]
  next h =>
    apply stopIndex_eq
    · norm_num [inner,goal,lower,upper,h,Chebyshev.weight]
    intro i hi
    interval_cases i <;> norm_num [inner,goal,lower,upper,h,Chebyshev.weight]

def plan (n : ℕ) : Plan n :=
  if h : n < 2 then .direct (List.finRange n)
  else .nested (fun A => Spokes.trim A ⟨0,by omega⟩) (order n) (keep n)
    (inner (n/2)) (plan (n/2))
termination_by n
decreasing_by omega

/-- The mathematical chain for arbitrary real networks, using precisely
the same orders and tolerance tests as the executable rational plan. -/
noncomputable def chain {n : ℕ} (A : Mat n) : Chain n :=
  if h : n < 2 then .direct A (List.finRange n)
  else
    let B := Spokes.trim A ⟨0,by omega⟩
    let S := Partial.reduced B (order n) (keep n)
    .nested B (order n) (keep n) (chain S) (lower (n/2)) (upper (n/2)) (inner (n/2)).index
termination_by n
decreasing_by omega

theorem view_eq_chain (A : Mat n ℚ) : (plan n).view A = chain (real A) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [plan,chain]
    split
    · rfl
    next h =>
      dsimp only [Plan.view]
      rw [ih (n/2) (by omega),level_real,Spokes.real_trim]
      rfl

theorem valid_chain (A : Mat n) (h : Network A) :
    Chain.Valid (chain A) A (lower n) (upper n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [chain]
    split
    · next done =>
      simpa [lower,upper,done] using Chain.Valid.direct h
        (show Complete (List.finRange n) from List.mem_finRange)
    next more =>
      let r : Fin n := ⟨0,by omega⟩
      have reduced := Spokes.network r h
      have hs := Partial.network (order n) (keep n) reduced
      have child := ih (n/2) (by omega) _ hs
      have sym (x y : Vec n) : dotProduct (A *ᵥ x) y = dotProduct (A *ᵥ y) x := by
        have eq : Aᵀ = A := Matrix.ext fun i j => h.symm j i
        rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,eq]
      have v := Chain.Valid.nested (l := order n) (e := keep n) reduced zero_lt_one
        (by norm_num : (1:ℝ) ≤ 2) (inner (n/2)).tolerance (by norm_num [inner,goal])
        sym (fun x => by rw [one_mul]; exact Spokes.compare r h x) child
        (inner (n/2)).positive (inner (n/2)).ordered
      norm_num [lower,upper,more,inner,goal,Target.index] at v ⊢
      exact v

theorem valid (A : Mat n ℚ) (h : Network (real A)) :
    Chain.Valid ((plan n).view A) (real A) (lower n) (upper n) := by
  rw [view_eq_chain]
  exact valid_chain _ h

/-- One unit per matrix entry and per elementary edit. -/
def price {n : ℕ} (_ : Mat n) := n^2
def budget {n : ℕ} (_ : Mat n) := 3*n^2

private theorem local_price (A : Mat n) (l : List (Fin n)) (len : l.length ≤ n) :
    n^2 + 2*(build A l).ops.length*1 ≤ 3*n^2 := by
  have cap := (length_bound A l).trans (Nat.mul_le_mul_right n len)
  rw [← sq] at cap
  omega

theorem geometric (A : Mat n ℚ) :
    Chain.Geometric price budget 1 ((plan n).view A) (real A) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [plan]
    split
    · rw [Plan.view,Chain.Geometric]
      exact local_price _ _ (by simp)
    next more =>
      let r : Fin n := ⟨0,by omega⟩
      let S := (level (Spokes.trim A r) (order n) (keep n)).matrix
      have tail := ih (n/2) (by omega) S
      unfold S at tail
      rw [level_real] at tail
      rw [Plan.view,Chain.Geometric]
      refine ⟨local_price _ _ ?_,?_,tail⟩
      · simpa [order] using
          List.length_filter_le (fun i : Fin n => decide (n/2 ≤ i.val)) (List.finRange n)
      change 2*(inner (n/2)).index*(3*(n/2)^2) ≤ 3*n^2
      rw [count]
      have le : 2*(n/2) ≤ n := by omega
      have cap := Nat.pow_le_pow_left le 2
      rw [mul_pow] at cap
      split <;> norm_num at cap ⊢ <;> omega

/-- No chain or spectral bound is supplied to this rational solve. -/
def solve (A : Mat n ℚ) (ε : ℚ) (pos : 0 < ε) (b x : Vector ℚ n) :=
  (plan n).solve A (goal n ε pos) b x

open MatrixAlgorithms.RationalVector

theorem approximate (A : Mat n ℚ) (h : Network (real A)) (ε : ℚ) (pos : 0 < ε)
    (b x : Vector ℚ n) {z : Vec n} (sol : real A *ᵥ z = embed b) :
    Real.sqrt (energy (real A).mulVecLin (embed (solve A ε pos b x) - z)) ≤
      ε * Real.sqrt (energy (real A).mulVecLin (embed x-z)) :=
  (plan n).approximate A (goal n ε pos) (valid A h) b x sol


/-- Interpret the output by a metered real execution. The charge here
counts only dense entry reads and triangular edits in the inner solves
and the outer products. It excludes preparation and vector operations. -/
theorem query_cost (A : Mat n ℚ) (ε : ℚ) (pos : 0 < ε) (b x : Vector ℚ n) :
    let t := goal n ε pos
    let ans := Chain.iterate price 1 ((plan n).view A) (real A) (embed b) (embed x)
      t.m t.M t.count
    ans.1 = embed (solve A ε pos b x) ∧ ans.2 ≤ 6*n^2*t.count ∧
      t.count ≤ steps t.m t.M t.ε := by
  simp only [Chain.iterate_eq,solve,Plan.solve,store_eq,Target.iterate]
  refine ⟨?_,?_,Target.count_le _⟩
  · rw [Chebyshev.Rational.solve_embed (product_embed A) ((plan n).query_embed A)]
    rfl
  rw [smul_eq_mul,mul_comm (6*n^2)]
  apply Nat.mul_le_mul_left
  simpa only [budget,← mul_assoc,Nat.reduceMul] using (geometric A).bound price budget 1

end GraphAlgorithms.Schur.Halving

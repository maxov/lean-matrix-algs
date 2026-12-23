import Algorithms.Matrix.Rational.Theory.Schur
import Applications.Cut.Nonuniform.Embedding.Theory.Base

/-!
Executable rational Gram factorization. Each step stores its pivot column, then
subtracts its rank-one contribution before continuing with the remaining rows.
A base-four expansion supplies the coordinates for each reciprocal pivot.
-/

open Finset
namespace SC

section
variable {V : Type} [Fintype V]

private theorem shift_form [DecidableEq V] (Q : V → V → ℚ)
    (hs : ∀ x y, Q x y = Q y x) (f : V → ℚ) (p : V) (a : ℚ) :
    (∑ x, ∑ y, (f x + if x = p then a else 0) * Q x y * (f y + if y = p then a else 0)) =
      (∑ x, ∑ y, f x * Q x y * f y) + 2*a*(∑ x, f x * Q x p) + a^2 * Q p p := by
  simp only [add_mul, mul_add, sum_add_distrib]
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_eq', mem_univ, ite_true]
  have hcross : (∑ x, ∑ y, if x = p then a * Q x y * f y else 0) =
      a * ∑ y, f y * Q y p := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [sum_ite_eq', mem_univ, ite_true, hs p y]
    ring
  rw [hcross, ← sum_mul]
  ring

theorem two_entries [DecidableEq V] (Q : V → V → ℚ)
    (hs : ∀ x y, Q x y = Q y x) (hp : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y)
    (x p : V) (a : ℚ) :
    0 ≤ Q x x + 2*a*Q x p + a^2 * Q p p := by
  have h := hp (fun y => (if y = x then 1 else 0) + (if y = p then a else 0))
  rw [shift_form Q hs (fun y => if y = x then 1 else 0) p a] at h
  simpa only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    sum_ite_eq', mem_univ, ite_true] using h

export MatrixAlgorithms.Rational (residual)

theorem residual_psd (Q : V → V → ℚ) (hs : ∀ x y, Q x y = Q y x)
    (hp : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y)
    (p : V) (h : Q p p ≠ 0) (f : V → ℚ) :
    0 ≤ ∑ x, ∑ y, f x * residual Q p x y * f y := by
  classical
  let b := ∑ x, f x * Q x p
  have ht := hp (fun x => f x + if x = p then (-b / Q p p) else 0)
  rw [shift_form Q hs f p (-b / Q p p)] at ht
  have hprod : (∑ x, ∑ y, f x * (Q x p * Q y p / Q p p) * f y) = b^2 / Q p p := by
    unfold b
    rw [sq, sum_mul_sum]
    simp only [sum_div]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    ring
  simp only [residual, mul_sub, sub_mul, sum_sub_distrib, hprod]
  refine ht.trans_eq ?_
  change _ + 2 * (-b / Q p p) * b + _ = _
  field_simp
  ring

end

namespace Eliminate

/-- Expand each base-four digit as at most three copies of a square. -/
def digitVector : ℕ → ℕ → Σ n : ℕ, Fin n → ℚ
  | 0, _ => ⟨0, fun _ => 0⟩
  | k+1, a =>
    let v := digitVector k (a / 4)
    ⟨a % 4 + v.1, Fin.append (fun _ => 1) (fun i => 2 * v.2 i)⟩

theorem digitVector_correct (k a : ℕ) (ha : a < 4 ^ k) :
    (digitVector k a).1 ≤ 3 * k ∧ (a : ℚ) = ∑ i, ((digitVector k a).2 i)^2 := by
  induction k generalizing a with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [digitVector, this]
  | succ k ih =>
    have ht : a / 4 < 4 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]
      exact ha
    obtain ⟨hm, hu⟩ := ih (a / 4) ht
    simp only [digitVector]
    refine ⟨by omega, ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, one_pow, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, mul_pow]
    rw [← Finset.mul_sum univ (fun i => ((digitVector k (a / 4)).2 i)^2) ((2 : ℚ)^2), ← hu]
    norm_num
    exact_mod_cast (Nat.mod_add_div a 4).symm

def squareVector (q : ℚ) : Σ n : ℕ, Fin n → ℚ :=
  let a := q.num.natAbs * q.den
  let v := digitVector (Nat.log 4 a + 1) a
  ⟨v.1, fun i => v.2 i / q.den⟩

theorem squareVector_correct (q : ℚ) (hq : 0 ≤ q) :
    (squareVector q).1 ≤ 3 * (Nat.log 4 (q.num.natAbs * q.den) + 1) ∧
    q = ∑ i, ((squareVector q).2 i)^2 := by
  obtain ⟨hm, hu⟩ := digitVector_correct _ _
    (Nat.lt_pow_succ_log_self (b := 4) (by decide) (q.num.natAbs * q.den))
  refine ⟨hm, ?_⟩
  simp only [squareVector, div_pow, ← sum_div, ← hu, Nat.cast_mul]
  have hn : (q.num.natAbs : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)]
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  rw [hn]
  calc
    q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
    _ = _ := by field_simp

variable {V : Type}

/-- Look up a stored column, falling back to direct evaluation outside the table. -/
private def column [DecidableEq V] (f : V → ℚ) (x : V) : List (V × ℚ) → ℚ
  | [] => f x
  | (y, a) :: tail => if y = x then a else column f x tail

theorem column_map [DecidableEq V] (f : V → ℚ) (x : V) (rows : List V) :
    column f x (rows.map fun y => (y, f y)) = f x := by
  induction rows with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y = x <;> simp [column, h, ih]

private def attachPivot (v : Σ n : ℕ, V → Fin n → ℚ) (c : V → ℚ)
    (u : Σ m : ℕ, Fin m → ℚ) : Σ k : ℕ, V → Fin k → ℚ :=
  ⟨v.1 + u.1, fun x => Fin.append (v.2 x) (fun i => c x * u.2 i)⟩

private theorem attachPivot_correct (Q : V → V → ℚ) (p : V)
    (v : Σ n : ℕ, V → Fin n → ℚ)
    (hv : ∀ x y, residual Q p x y = ∑ i, v.2 x i * v.2 y i)
    (u : Σ m : ℕ, Fin m → ℚ) (hu : (Q p p)⁻¹ = ∑ i, (u.2 i)^2) (x y : V) :
    let w := attachPivot v (fun z => Q z p) u
    Q x y = ∑ i, w.2 x i * w.2 y i := by
  simp only [attachPivot]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right, ← hv]
  have hprod : (∑ i, Q x p * u.2 i * (Q y p * u.2 i)) = Q x p * Q y p / Q p p := by
    rw [div_eq_mul_inv, hu, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  rw [hprod, residual, sub_add_cancel]

/-- Process the list in order, skipping zero pivots. A stored column prevents
repeated expansion of the previously computed Schur complements. -/
def eliminate [DecidableEq V] (vertices : List V) :
    List V → (V → V → ℚ) → Σ k : ℕ, V → Fin k → ℚ
  | [], _ => ⟨0, fun _ _ => 0⟩
  | p :: rows, Q =>
    let a := Q p p
    if a = 0 then eliminate vertices rows Q
    else
      let f := fun y => Q y p
      let table := vertices.map fun y => (y, f y)
      let c := fun x => column f x table
      let R := fun x y => Q x y - c x * c y / a
      attachPivot (eliminate vertices rows R) c (squareVector a⁻¹)

private theorem zero_pivot [Fintype V] [DecidableEq V] (Q : V → V → ℚ)
    (hs : ∀ x y, Q x y = Q y x) (hp : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y)
    (p : V) (h0 : Q p p = 0) (y : V) : Q p y = 0 := by
  rw [hs p y]
  by_contra h
  have test := two_entries Q hs hp y p (-(Q y y + 1) / (2 * Q y p))
  have ht : 2 * (-(Q y y + 1) / (2 * Q y p)) * Q y p = -(Q y y + 1) := by
    field_simp
  rw [h0, mul_zero, ht] at test
  linarith only [test]

theorem eliminate_correct [Fintype V] [DecidableEq V] (vertices rows : List V)
    (Q : V → V → ℚ) (hs : ∀ x y, Q x y = Q y x)
    (hp : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y)
    (hm : ∀ x, x ∉ rows → ∀ y, Q x y = 0) (x y : V) :
    Q x y = ∑ i, (eliminate vertices rows Q).2 x i * (eliminate vertices rows Q).2 y i := by
  induction rows generalizing Q x y with
  | nil => simp [eliminate, hm x (by simp)]
  | cons p rows ih =>
    by_cases h : Q p p = 0
    · have hrow (z : V) (hz : z ∉ rows) (w : V) : Q z w = 0 := by
        by_cases he : z = p
        · subst z
          exact zero_pivot Q hs hp p h w
        · exact hm z (by simp [he, hz]) w
      have heq : eliminate vertices (p :: rows) Q = eliminate vertices rows Q := by
        simp [eliminate, h]
      rw [heq]
      exact ih Q hs hp hrow x y
    · have hpos : 0 ≤ Q p p := by simpa using two_entries Q hs hp p p 0
      have hsym (z w : V) : residual Q p z w = residual Q p w z := by
        simp only [residual, hs z w, mul_comm (Q z p) (Q w p)]
      have hrow (z : V) (hz : z ∉ rows) (w : V) : residual Q p z w = 0 := by
        by_cases he : z = p
        · subst z
          rw [residual, hs w p, mul_div_cancel_left₀ _ h, sub_self]
        · have hz' : z ∉ p :: rows := by simp [he, hz]
          simp [residual, hm z hz']
      have hv := ih (residual Q p) hsym (residual_psd Q hs hp p h) hrow
      have hu := (squareVector_correct (Q p p)⁻¹ (inv_nonneg.mpr hpos)).2
      have heq : eliminate vertices (p :: rows) Q =
          attachPivot (eliminate vertices rows (residual Q p)) (fun z => Q z p)
            (squareVector (Q p p)⁻¹) := by
        simp only [eliminate, ite_eq_right h, column_map]
        rfl
      rw [heq]
      exact attachPivot_correct Q p (eliminate vertices rows (residual Q p)) hv _ hu x y

end Eliminate

variable {V : Type}

/-- Factor using a supplied traversal. Its order and any repetitions are immaterial
for correctness, provided each vertex appears. -/
def factorList [DecidableEq V] (vertices : List V) (Q : V → V → ℚ) : Σ k : ℕ, V → Fin k → ℚ :=
  Eliminate.eliminate vertices vertices Q

theorem factorList_correct [Fintype V] [DecidableEq V] (vertices : List V)
    (hall : ∀ x, x ∈ vertices) (Q : V → V → ℚ) (hs : ∀ x y, Q x y = Q y x)
    (hp : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y) (x y : V) :
    Q x y = ∑ i, (factorList vertices Q).2 x i * (factorList vertices Q).2 y i :=
  Eliminate.eliminate_correct vertices vertices Q hs hp
    (fun z hz => False.elim (hz (hall z))) x y

variable [Fintype V]

section
variable [LinearOrder V]

/-- Obtain an executable rational Gram factorization in vertex order. -/
def factor (Q : V → V → ℚ) : Σ k : ℕ, V → Fin k → ℚ :=
  factorList (univ.sort (· ≤ ·)) Q

theorem factor_correct (Q : V → V → ℚ) (hs : ∀ x y, Q x y = Q y x)
    (hp : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y) (x y : V) :
    Q x y = ∑ i, (factor Q).2 x i * (factor Q).2 y i :=
  factorList_correct (univ.sort (· ≤ ·)) (fun z => (mem_sort _).mpr (mem_univ z)) Q hs hp x y

theorem factor_distances (Q : V → V → ℚ) (hs : ∀ x y, Q x y = Q y x)
    (hp : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y) (x y : V) :
    energy ((fun i => ((factor Q).2 x i : ℝ)) - (fun i => ((factor Q).2 y i : ℝ))) =
      ((Q x x + Q y y - 2 * Q x y : ℚ) : ℝ) := by
  have hv := factor_correct Q hs hp
  rw [hv x x, hv y y, hv x y]
  simp only [Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sum]
  exact dist_of_gram (fun z i => ((factor Q).2 z i : ℝ)) x y

end

/-- Each nonnegative rational is a sum of at most three squares per base-four
digit of the product of its numerator and denominator. -/
theorem rational_squares (q : ℚ) (hq : 0 ≤ q) :
    ∃ m : ℕ, m ≤ 3 * (Nat.log 4 (q.num.natAbs * q.den) + 1) ∧
      ∃ u : Fin m → ℚ, q = ∑ i, (u i)^2 := by
  obtain ⟨hm, hu⟩ := Eliminate.squareVector_correct q hq
  exact ⟨_, hm, _, hu⟩

/-- Every finite rational symmetric positive semidefinite matrix is an exact Gram
matrix of rational vectors, with no assumption on the rank. -/
theorem rational_gram (Q : V → V → ℚ)
    (hs : ∀ x y, Q x y = Q y x) (hp : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y) :
    ∃ (n : ℕ) (v : V → Fin n → ℚ), ∀ x y, Q x y = ∑ i, v x i * v y i := by
  let : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  exact ⟨_, (factor Q).2, factor_correct Q hs hp⟩

/-- Casting rational Gram factors to reals preserves the squared distances. -/
theorem rational_distances (Q : V → V → ℚ)
    (hs : ∀ x y, Q x y = Q y x) (hp : ∀ f : V → ℚ, 0 ≤ ∑ x, ∑ y, f x * Q x y * f y) :
    ∃ (n : ℕ) (v : V → Fin n → ℚ), ∀ x y,
      energy ((fun i => (v x i : ℝ)) - (fun i => (v y i : ℝ))) =
        ((Q x x + Q y y - 2 * Q x y : ℚ) : ℝ) := by
  let : LinearOrder V := WellOrderingRel.isWellOrder.linearOrder
  exact ⟨_, (factor Q).2, factor_distances Q hs hp⟩

end SC

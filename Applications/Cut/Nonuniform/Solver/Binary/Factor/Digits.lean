import Applications.Cut.Nonuniform.Elimination.Theory.Eliminate
import Algorithms.Matrix.Rational.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-! Binary construction of the square vector of a rational number.
Indexing the base-four digits independently keeps the enumeration unary
only in the bit length. Each digit emits at most three coordinates. -/
namespace SC.Solver.Factor
open Turing.MultiTapeTM Eliminate

def digits (k a : ℕ) : List ℚ :=
  ((List.range k).map fun i => List.replicate (a / 4^i % 4) ((2:ℚ)^i)).flatten

def squares (q : ℚ) :=
  let a := q.num.natAbs * q.den
  (digits (Nat.log 4 a + 1) a).map (· / (q.den:ℚ))

theorem digits_eq (k a : ℕ) : digits k a = List.ofFn (digitVector k a).2 := by
  induction k generalizing a with
  | zero => simp [digits,digitVector]
  | succ k ih =>
    have eq : (fun i => 2 * (digitVector k (a/4)).2 i) =
        (fun q : ℚ => 2*q) ∘ (digitVector k (a/4)).2 := rfl
    rw [digitVector,List.ofFn_fin_append,List.ofFn_const,eq,←List.map_ofFn,←ih]
    simp [digits,List.range_succ_eq_map,Function.comp_def,pow_succ',List.map_flatten,
      Nat.div_div_eq_div_mul]

theorem squares_eq (q : ℚ) : squares q = List.ofFn (squareVector q).2 := by
  simp [squares,squareVector,digits_eq,List.map_ofFn,Function.comp_def]

private theorem log_four (a : ℕ) : Nat.log 4 a = Nat.log 2 a / 2 := by
  by_cases ha : a = 0
  · simp [ha]
  have eq (i : ℕ) : i ≤ Nat.log 4 a ↔ i ≤ Nat.log 2 a / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide),Nat.le_log_iff_pow_le (by decide) ha,
      Nat.le_log_iff_pow_le (by decide) ha,mul_comm, pow_mul]
    rfl
  exact Nat.le_antisymm ((eq _).mp le_rfl) ((eq _).mpr le_rfl)

attribute [local irreducible] encRat encNat encIntBin encUnary
variable {α : Type} {e : α ↪ List Bool} {a i : α → ℕ}

private theorem digit_polyTime (ha : ComputableInPolyTime a e encNat)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun x => a x / 4^(i x) % 4) e encUnary := by
  have hp : ComputableInPolyTime (fun x => 4^(i x)) e encNat :=
    (ComputableInPolyTime.binary_two_pow.comp
      (show ComputableInPolyTime (fun x => 2*i x) e encUnary by polytime)).of_enc_eq
        fun x => congrArg encNat (show 4^(i x) = 2^(2*i x) by rw [pow_mul]; norm_num)
  have hm : ComputableInPolyTime (fun x => a x / 4^(i x) % 4) e encNat := by polytime
  let digit (d : ℕ) := if d = 0 then 0 else if d = 1 then 1 else if d = 2 then 2 else 3
  have hd : ComputableInPolyTime digit encNat encUnary := by polytime [digit]
  refine (hd.comp hm).of_enc_eq fun x => congrArg encUnary ?_
  simp only [Function.comp_apply,digit]
  split_ifs <;> omega

@[local fun_prop] private theorem chunk_polyTime (ha : ComputableInPolyTime a e encNat)
    (hi : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime
      (fun x => List.replicate (a x / 4^(i x) % 4) ((2:ℚ)^i x)) e (encList encRat) := by
  have hd := digit_polyTime ha hi
  have hp : ComputableInPolyTime (fun x => (2:ℚ)^i x) e encRat :=
    (ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.binary_two_pow.comp hi)).of_enc_eq
      fun _ => congrArg encRat (by simp)
  polytime

@[local fun_prop] private theorem digits_polyTime (hi : ComputableInPolyTime i e encUnary)
    (ha : ComputableInPolyTime a e encNat) :
    ComputableInPolyTime (fun x => digits (i x) (a x)) e (encList encRat) := by
  polytime [digits]

@[fun_prop] theorem squares_polyTime :
    ComputableInPolyTime squares encRat (encList encRat) := by
  have ha : ComputableInPolyTime (fun q : ℚ => q.num.natAbs * q.den) encRat encNat := by polytime
  have hl := ComputableInPolyTime.binary_log_two.comp ha
  have hk : ComputableInPolyTime (fun q : ℚ => Nat.log 2 (q.num.natAbs * q.den) / 2 + 1)
      encRat encUnary := by polytime
  have hc := digits_polyTime hk ha
  have hd := ComputableInPolyTime.rat_natCast.comp ComputableInPolyTime.rat_den
  unfold squares
  simp only [log_four]
  polytime

end SC.Solver.Factor

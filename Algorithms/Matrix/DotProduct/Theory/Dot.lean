import Algorithms.Matrix.DotProduct.Theory.Pair
import Algorithms.Matrix.DotProduct.Theory.IntegerDot

namespace BitComplexity.Bit
variable {n : ℕ}

def pair (x y : ℤ) : Pair :=
  ⟨decide (x < 0),decide (y < 0),x.natAbs.bits,y.natAbs.bits⟩

theorem bits_value (n : ℕ) : value n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [value]
  | bit b n ok ih =>
    rw [Nat.bits_append_bit n b ok,value,ih]
    cases b <;> simp [Nat.bit]; omega

theorem signed_value (x : ℤ) : signed (decide (x < 0)) x.natAbs.bits = x := by
  simp only [signed,bits_value,decide_eq_true_eq]
  split <;> omega

def pairs (x y : Fin n → ℤ) := List.ofFn fun i => pair (x i) (y i)

theorem pairs_dot (x y : Fin n → ℤ) : dot (pairs x y) = IntegerDot.dot x y := by
  have list (l : List Pair) : dot l = (l.map (fun a => a.left * a.right)).sum := by
    induction l <;> simp [dot, *]
  rw [list,pairs,List.map_ofFn,List.sum_ofFn]
  simp [Pair.left,Pair.right,pair,signed_value,IntegerDot.dot]

end BitComplexity.Bit

import BitComplexity.StreamingDot
import BitComplexity.IntegerDot
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace BitComplexity.Bit
variable {n b : ℕ}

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

theorem paired {x y : Fin n → ℤ} (hx : IntegerDot.Small x b) (hy : IntegerDot.Small y b) :
    ∃ u v, Runs (.ready (stream (pairs x y)) [] []) (.halt u v) (73*scale n b) ∧
      answer u v = IntegerDot.dot x y := by
  have h : Fits (pairs x y) b := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    simp only [pair,Nat.size_eq_bits_len,Nat.size_le]
    exact ⟨hx i,hy i⟩
  rw [← pairs_dot]
  simpa only [pairs,List.length_ofFn] using streaming _ b h

theorem mixed : ∃ u v,
    Runs (.ready (stream (pairs ![2,-2] ![-3,-3])) [] []) (.halt u v) (73*scale 2 2) ∧
      answer u v = 0 := by
  have h := paired (b := 2) (x := ![2,-2]) (y := ![-3,-3])
    (by intro i; fin_cases i <;> decide) (by intro i; fin_cases i <;> decide)
  simpa [IntegerDot.dot,Fin.sum_univ_two] using h

end BitComplexity.Bit

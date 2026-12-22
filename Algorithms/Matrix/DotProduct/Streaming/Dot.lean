import Algorithms.Matrix.DotProduct.Theory.Dot
import Algorithms.Matrix.DotProduct.Streaming.Invariant
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace BitComplexity.Bit
variable {n b : ℕ}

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

import Algorithms.Matrix.DotProduct.Compiled

/-! Bound the standard binary input in terms of n and a strict
magnitude bound. Each unary field component is charged separately. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r n w b : ℕ}

variable {x y : Fin n → ℤ}

def inputSize (n b : ℕ) := 2*(n+1)*(n+6+2^b)+1

theorem array_size (hx : IntegerDot.Small x b) (a : Cell) (h : a ∈ array x) :
    (encode a).length + 1 ≤ n+6+2^b := by
  have bit (t : Bool) : (encode t).length = 1 := rfl
  rcases List.mem_cons.mp h with rfl|h
  · simp only [word,Q.ofNat,prod_size,unary_size,bit]
    have := Nat.two_pow_pos b
    omega
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  have := hx i
  simp only [field,integer,prod_size,unary_size,bit]
  omega

theorem dot_size (hx : IntegerDot.Small x b) (hy : IntegerDot.Small y b) :
    (encode (dotInput x y)).length ≤ inputSize n b := by
  have size : (dotInput x y).length = 2*(n+1) := by
    simp [dotInput,array,two_mul]; omega
  unfold inputSize
  rw [← size]
  apply table_size
  intro a h
  rcases List.mem_append.mp h with h|h
  · exact array_size hx a h
  exact array_size hy a h

end
end BitComplexity.Wire.RAM

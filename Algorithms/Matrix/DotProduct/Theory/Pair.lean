import Algorithms.Matrix.DotProduct.Theory.Arithmetic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.DeriveFintype

/-! Input alphabet, signed bit pairs, their stream encoding and a bound
on the sum of absolute products. The machine consumes this representation. -/
namespace BitComplexity.Bit

inductive Symbol where
  | signs (x y : Bool)
  | digit (b : Bool)
  | sep
  deriving DecidableEq, Fintype

abbrev Stream := List Symbol

structure Pair where
  sx : Bool
  sy : Bool
  x : Bits
  y : Bits

def stream : List Pair → Stream
  | [] => []
  | a::s => .signs a.sx a.sy ::
    (a.x.reverse.map Symbol.digit ++ .sep :: (a.y.reverse.map Symbol.digit ++ .sep :: stream s))

def signed (s : Bool) (x : Bits) : ℤ := if s then -(value x : ℤ) else value x
def Pair.left (a : Pair) := signed a.sx a.x
def Pair.right (a : Pair) := signed a.sy a.y

def dot : List Pair → ℤ
  | [] => 0
  | a::s => a.left * a.right + dot s

def weight : List Pair → ℕ
  | [] => 0
  | a::s => value a.x * value a.y + weight s

def Fits (s : List Pair) (b : ℕ) := ∀ a ∈ s, a.x.length ≤ b ∧ a.y.length ≤ b

theorem weight_lt (s : List Pair) (b : ℕ) (h : Fits s b) :
    weight s < 2^(2*b + Nat.clog 2 (s.length+1)) := by
  have bound (s : List Pair) (g : Fits s b) : weight s ≤ s.length * 2^(2*b) := by
    induction s with
    | nil => simp [weight]
    | cons a s ih =>
      obtain ⟨hx,hy⟩ := g a (by simp)
      have bx := (size a.x).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hx)
      have by' := (size a.y).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hy)
      have prod := Nat.mul_le_mul bx.le by'.le
      rw [← pow_add,← two_mul] at prod
      rw [weight,List.length_cons,Nat.succ_mul,add_comm (s.length * _)]
      exact Nat.add_le_add prod (ih (fun a ha => g a (by simp [ha])))
  rw [pow_add,mul_comm]
  exact (bound s h).trans_lt (Nat.mul_lt_mul_of_pos_right
    ((Nat.lt_succ_self _).trans_le (Nat.le_pow_clog (by decide) _)) (Nat.two_pow_pos _))

end BitComplexity.Bit

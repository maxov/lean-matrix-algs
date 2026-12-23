import Applications.Cut.Nonuniform.Elimination.Theory.Eliminate
import Applications.Cut.Nonuniform.Weight.Scale
import Mathlib.Data.List.OfFn

/-! A low-to-high traversal emits the same sequence of coefficients as
the dependent vector in the rational Gram construction. -/
namespace SC.Digits
open Eliminate

def pieces (k a : ℕ) (z : ℚ) := List.ofFn fun i => z * (digitVector k a).2 i

theorem step (k a : ℕ) (z : ℚ) :
    pieces (k+1) a z = List.replicate (a%4) z ++ pieces k (a/4) (z+z) := by
  change List.ofFn ((fun t => z*t) ∘ (digitVector (k+1) a).2) = _
  rw [← List.map_ofFn]
  simp only [digitVector,List.ofFn_fin_append,List.map_append]
  simp [List.map_ofFn,pieces,Function.comp_def,
    show ∀ t : ℚ, z*(2*t) = (z+z)*t by intro t; ring]

theorem zero (k : ℕ) (z : ℚ) : pieces k 0 z = [] := by
  induction k generalizing z with
  | zero => simp [pieces,digitVector]
  | succ k ih => simp [step,ih]

theorem length (k a : ℕ) (z : ℚ) (h : a < 4^k) :
    (pieces k a z).length ≤ 3*k := by
  rw [pieces,List.length_ofFn]
  exact (digitVector_correct k a h).1

theorem quarter (a : ℕ) : ⌈((a : ℚ)-3)/4⌉₊ = a/4 := by
  apply eq_of_forall_ge_iff
  intro j
  rw [Nat.ceil_le,div_le_iff₀ (by norm_num : (0 : ℚ) < 4),sub_le_iff_le_add]
  have eq : a ≤ j*4 + 3 ↔ a/4 ≤ j := by omega
  exact_mod_cast eq

def depth (q : ℚ) := Nat.log 4 (WeightRAM.product q)+1
def values (q : ℚ) := List.ofFn (squareVector q).2

theorem values_eq (q : ℚ) :
    values q = pieces (depth q) (WeightRAM.product q) (1 / q.den) := by
  simp only [values,pieces,squareVector,depth,WeightRAM.product]
  apply congrArg List.ofFn
  funext i
  ring

end SC.Digits

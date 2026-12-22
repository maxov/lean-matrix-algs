import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort

/-! Accumulate a stream into a zero-initialized table. Repeated keys
and zero increments still cost one update per record. -/
namespace MatrixAlgorithms.COO
open Finset
variable {I K R : Type*} [DecidableEq K] [AddCommMonoid R]

def scatter (xs : List I) (key : I → K) (val : I → R) : (K → R) × ℕ :=
  xs.foldr (fun i acc =>
    (Function.update acc.1 (key i) (val i + acc.1 (key i)),acc.2+1)) (0,0)

theorem scatter_cost (xs : List I) (key : I → K) (val : I → R) :
    (scatter xs key val).2 = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => exact congrArg Nat.succ ih

theorem scatter_spec (xs : List I) (key : I → K) (val : I → R) (k : K) :
    (scatter xs key val).1 k = (xs.map (fun i => if k = key i then val i else 0)).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    change Function.update (scatter xs key val).1 (key i)
      (val i + (scatter xs key val).1 (key i)) k = _
    by_cases h : k = key i <;> simp [h]

theorem scatter_finset [DecidableEq I] (A : Finset I) (key : I → K) (val : I → R) (k : K) :
    (scatter A.toList key val).1 k = ∑ i ∈ A with key i = k, val i := by
  rw [scatter_spec,← List.sum_toFinset _ A.nodup_toList,toList_toFinset,sum_filter]
  simp only [eq_comm]

end MatrixAlgorithms.COO

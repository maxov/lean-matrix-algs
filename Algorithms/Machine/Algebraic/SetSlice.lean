module
public import Algorithms.Machine.Algebraic.Vector

/-! Replacing one array entry in memory implements list update.
An index beyond the slice leaves its contents unchanged. -/
public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

theorem setSlice {V : Type*} {mem : ℕ → V} {p : ℕ} {xs : List V}
    (data : OutputsSlice mem p xs) (i : ℕ) (v : V) :
    OutputsSlice (Function.update mem (p+i) v) p (xs.set i v) := by
  intro j hj
  rw [List.getElem_set]
  split
  next eq => subst j; exact Function.update_self ..
  next ne =>
    rw [Function.update_of_ne (by omega : p+j ≠ p+i)]
    exact data j (by simpa using hj)

end RAMLib.Algebraic

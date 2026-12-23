module
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin

/-! A forward scan writing indices to a table keyed by array values
leaves the last index of every nonempty fibre. No default is needed. -/
@[expose] public section
namespace RAMLib.Sequence
open Finset
variable {n : ℕ} {α β : Type*} [DecidableEq α] [DecidableEq β]
    (key : Fin n → α)

def lastMatch (i : Fin n) : Fin n :=
  (univ.filter fun j => key j = key i).max' ⟨i,by simp⟩

theorem lastMatch_key (i : Fin n) : key (lastMatch key i) = key i :=
  (mem_filter.mp (max'_mem (univ.filter fun j => key j = key i) ⟨i,by simp⟩)).2

theorem le_lastMatch (i j : Fin n) (h : key j = key i) : j ≤ lastMatch key i :=
  le_max' (univ.filter fun k => key k = key i) j (mem_filter.mpr ⟨mem_univ _,h⟩)

@[simp] theorem lastMatch_eq (i j : Fin n) :
    lastMatch key i = lastMatch key j ↔ key i = key j := by
  constructor
  · intro eq
    simpa only [lastMatch_key] using congrArg key eq
  intro eq
  exact le_antisymm (le_lastMatch key _ _ ((lastMatch_key _ _).trans eq))
    (le_lastMatch key _ _ ((lastMatch_key _ _).trans eq.symm))

theorem lastMatch_congr {other : Fin n → β}
    (h : ∀ i j, key i = key j ↔ other i = other j) : lastMatch key = lastMatch other := by
  funext i
  exact le_antisymm (le_lastMatch _ _ _ ((h _ _).mp (lastMatch_key key i)))
    (le_lastMatch _ _ _ ((h _ _).mpr (lastMatch_key other i)))

end RAMLib.Sequence

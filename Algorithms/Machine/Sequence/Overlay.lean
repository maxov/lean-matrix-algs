module
public import Algorithms.Machine.Algebraic.Column

/-! Content of a column after scattering a list of keyed updates. -/
@[expose] public section
namespace RAMLib.Algebraic.Column
variable {α β : Type*} [DecidableEq α]

def overlay (base data : α → β) : List α → α → β
  | [] => base
  | i::is => Function.update (overlay base data is) i (data i)

theorem overlay_apply (base data : α → β) (xs : List α) (i : α) :
    overlay base data xs i = if i ∈ xs then data i else base i := by
  induction xs with
  | nil => simp [overlay]
  | cons x xs ih =>
    by_cases e : i = x
    · simp [overlay,e]
    simp [overlay,e,ih]

theorem overlay_eq {base data : α → β} {xs : List α}
    (same : ∀ i, i ∉ xs → base i = data i) :
    overlay base data xs = data := by
  funext i
  rw [overlay_apply]
  split
  · rfl
  exact same _ ‹_›

end RAMLib.Algebraic.Column

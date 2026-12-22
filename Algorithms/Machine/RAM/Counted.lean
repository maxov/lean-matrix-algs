module
public import Algorithms.Machine.RAM.Nested

/-! Derive a combined time and storage bound from a counted loop.
The guard and index can use any representation. -/
public section
namespace RAMLib.Clock
open Cslib.GenericRAM
variable {M : Model} {r n B : ℕ} {k : M.Config} {b : Cond M r}
    {x : Data M r} {c : Code M r}

theorem Checked.of_within {y : Data M r} (h : ExecWithin k c x y n) : Checked k c x y n n := by
  obtain ⟨j,le,run⟩ := h
  exact ⟨j,le,run,fun _ _ l hl u prefixRun => by
    obtain ⟨V,bd,safe⟩ := prefix_space prefixRun
    exact ⟨V,bd.trans (hl.trans le),safe⟩⟩

theorem counted (W : Finset M.Address) (I : ℕ → Data M r → Prop)
    (guard : ∀ i d, I i d → b.eval k d = some (decide (i < n)))
    (start : I 0 x)
    (step : ∀ i d, I i d → i < n →
      ∃ t, ExecWithin k c d t B ∧ I (i+1) t ∧ Frame Set.univ (↑W) d t) :
    ∃ t, Checked k (.loop b c) x t (n*(B+2)+2) (W.card+(B+2)) ∧ I n t := by
  apply Checked.counted W I guard start
  intro i d inv lt
  obtain ⟨t,run,next,fr⟩ := step i d inv lt
  exact ⟨t,Checked.of_within run,next,fr⟩

end RAMLib.Clock

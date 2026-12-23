module
public import Computation.Random.Online.Space
public import Computation.Algebraic.AddressSpace

/-! A width cap on workspace for online algebraic programs. Even paths
that eventually time out or fault cannot change any cell outside the word
address range. The random source uses a separate word memory. -/
@[expose] public section
namespace RAMLib.Online
open Cslib GenericRAM.Algebraic
noncomputable section
variable {r w j : ℕ}

namespace Flat

theorem move_high {s : Source} {p : Program r} {x y : State r}
    (h : Move s p x y) (hj : 2^s.width ≤ j) : y.2.mem j = x.2.mem j := by
  unfold Move step at h
  split at h
  · split at h
    · simp at h
      obtain ⟨_,rfl⟩ := h
      rfl
    simp at h
  split at h
  · next b hb =>
    simp at h
    subst y
    exact RAMLib.Algebraic.next_safe (s := ⟨x.1,x.2⟩) (t := b) (p := p.map erase) hb j hj
  all_goals simp at h

theorem path_high {s : Source} {p : Program r} {x y : State r} {n : ℕ}
    (path : Relation.RelatesInSteps (Move s p) x y n) (hj : 2^s.width ≤ j) :
    y.2.mem j = x.2.mem j := by
  induction path using Relation.RelatesInSteps.head_induction_on with
  | hrefl => rfl
  | hhead e _ ih => exact ih.trans (move_high e hj)

/-- A common set of possible writes for every prefix of every path. -/
theorem address_space (s : Source) (p : Program r) (x : State r) (fuel : ℕ) :
    Space s p x fuel (2^s.width) := by
  intro n _ y path
  exact ⟨Finset.range (2^s.width),by simp,fun _ h => (h trivial).elim,
    fun _ ha => path_high path (by simpa using ha)⟩

/-- Include all original input cells, even those which now hold zero.
Every other cell outside this finite set still holds the default value. -/
theorem live_cells {s : Source} {p : Program r} {x y : State r} {n a : ℕ}
    (fit : a ≤ 2^s.width) (init : ∀ j, a ≤ j → x.2.mem j = .inl 0)
    (path : Relation.RelatesInSteps (Move s p) x y n) :
    ∃ W : Finset ℕ, W.card ≤ min (a+n) (2^s.width) ∧
      ∀ j ∉ W, a ≤ j ∧ y.2.mem j = .inl 0 := by
  rcases le_total (a+n) (2^s.width) with h | h
  · obtain ⟨U,le,fr⟩ := prefix_space path
    refine ⟨Finset.range a ∪ U,(Finset.card_union_le ..).trans (by simpa [min_eq_left h]),?_⟩
    intro j hj
    simp only [Finset.mem_union,not_or,Finset.mem_range,not_lt] at hj
    exact ⟨hj.1,(fr.2 j hj.2).trans (init _ hj.1)⟩
  refine ⟨Finset.range (2^s.width),by simp [min_eq_right h],?_⟩
  intro j hj
  have high : 2^s.width ≤ j := by simpa using hj
  exact ⟨fit.trans high,(path_high path high).trans (init j (fit.trans high))⟩

theorem space_min (s : Source) (p : Program r) (x : State r) (fuel : ℕ) :
    Space s p x fuel (min fuel (2^s.width)) := by
  rcases le_total fuel (2^s.width) with h | h
  · rw [min_eq_left h]
    apply space
  rw [min_eq_right h]
  apply address_space

end Flat

end
end RAMLib.Online

import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.GCongr

/-! Heavy children in a rooted forest. Edges point toward the root.
The sizes and ranks used in the proof need no dynamic maintenance. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}

structure Rooted (p : V → V → Prop) : Prop where
  unique : Relator.RightUnique p
  height : ∃ h : V → ℕ, ∀ ⦃u v⦄, p u v → h v < h u

abbrev Above (p : V → V → Prop) := ReflTransGen p

theorem Rooted.no_return (h : Rooted p) (e : p u v) (r : Above p v u) : False := by
  obtain ⟨d,dec⟩ := h.height
  have le {a b} (z : Above p a b) : d b ≤ d a := by
    induction z with
    | refl => exact le_rfl
    | tail _ edge ih => exact (dec edge).le.trans ih
  exact (dec e).not_ge (le r)

theorem Rooted.same_child (h : Rooted p) (a : p x v) (b : p y v)
    (sx : Above p s x) (sy : Above p s y) : x = y := by
  rcases ReflTransGen.total_of_right_unique h.unique sx sy with r|r
  · rcases r.cases_head with eq|⟨z,e,w⟩
    · exact eq
    rw [h.unique e a] at w
    exact (h.no_return b w).elim
  rcases r.cases_head with eq|⟨z,e,w⟩
  · exact eq.symm
  rw [h.unique e b] at w
  exact (h.no_return a w).elim

variable [Fintype V]

def descendants (p : V → V → Prop) (v : V) := univ.filter fun s => Above p s v
def ancestors (p : V → V → Prop) (s : V) := univ.filter (Above p s)
def mass (p : V → V → Prop) (v : V) := (descendants p v).card
def Heavy (p : V → V → Prop) (x v : V) := p x v ∧ mass p v < 2*mass p x

@[simp] theorem mem_descendants : s ∈ descendants p v ↔ Above p s v := by simp [descendants]
@[simp] theorem mem_ancestors : v ∈ ancestors p s ↔ Above p s v := by simp [ancestors]

theorem mass_pos (p : V → V → Prop) (v : V) : 0 < mass p v :=
  card_pos.mpr ⟨v,mem_descendants.mpr .refl⟩

theorem descendants_mono (e : p u v) : descendants p u ⊆ descendants p v :=
  fun _ m => mem_descendants.mpr ((mem_descendants.mp m).tail e)

theorem mass_le (e : p u v) : mass p u ≤ mass p v := card_le_card (descendants_mono e)

theorem Rooted.heavy_unique (h : Rooted p) (a : Heavy p x v) (b : Heavy p y v) :
    x = y := by
  by_contra ne
  have dis : Disjoint (descendants p x) (descendants p y) :=
    disjoint_left.mpr fun _ sx sy => ne (h.same_child a.1 b.1
      (mem_descendants.mp sx) (mem_descendants.mp sy))
  have sub := card_le_card (union_subset (descendants_mono a.1) (descendants_mono b.1))
  rw [card_union_of_disjoint dis] at sub
  change mass p x + mass p y ≤ mass p v at sub
  have := a.2
  have := b.2
  omega

end GraphAlgorithms.DynamicForest

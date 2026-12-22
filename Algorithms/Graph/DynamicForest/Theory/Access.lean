import Algorithms.Graph.DynamicForest.Theory.Breaks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Preferred paths. Exposing a vertex changes preferred children on
its path to the root. Each newly preferred heavy child spends a credit.
All remaining changes and newly issued credits are at path breaks. -/
noncomputable section
namespace GraphAlgorithms.DynamicForest
open Finset Relation Classical
variable {V : Type} {p : V → V → Prop} {s t u v x y : V}
  {D : V → V → Prop}

structure Preferred (p D : V → V → Prop) : Prop where
  sub : ∀ ⦃x v⦄, D x v → p x v
  single : ∀ ⦃x y v⦄, D x v → D y v → x = y

def access (p D : V → V → Prop) (s x v : V) :=
  if Above p s v then p x v ∧ Above p s x else D x v

theorem Preferred.expose (d : Preferred p D) (h : Rooted p) (s : V) :
    Preferred p (DynamicForest.access p D s) := by
  constructor
  · intro x v m
    unfold DynamicForest.access at m
    split at m
    · exact m.1
    exact d.sub m
  intro x y v a b
  unfold DynamicForest.access at *
  by_cases r : Above p s v
  · rw [ite_eq_left r] at a b
    exact h.same_child a.1 b.1 a.2 b.2
  rw [ite_eq_right r] at a b
  exact d.single a b

variable [Fintype V]
def due (p D : V → V → Prop) (v : V) := ∃ x, Heavy p x v ∧ ¬D x v

def changed (D L : V → V → Prop) (v : V) := ¬ ∀ x, D x v ↔ L x v


def potential (p D : V → V → Prop) := (univ.filter (due p D)).card
def changes (D L : V → V → Prop) := (univ.filter (changed D L)).card

theorem Rooted.after_access (h : Rooted p) (top : Above p s v) (m : v ∉ breaks p s) :
    ¬ due p (access p D s) v := by
  have ex : ∃ x, Above p s x ∧ Heavy p x v := by
    by_contra bad
    exact m (mem_breaks.mpr ⟨top,bad⟩)
  obtain ⟨x,path,hx⟩ := ex
  rintro ⟨y,hy,off⟩
  rw [h.heavy_unique hy hx] at off
  exact off (by rw [access,ite_eq_left top]; exact ⟨hx.1,path⟩)

theorem Preferred.change_due (d : Preferred p D) (h : Rooted p) (top : Above p s v)
    (m : v ∉ breaks p s) (c : changed D (access p D s) v) : due p D v := by
  have ex : ∃ x, Above p s x ∧ Heavy p x v := by
    by_contra bad
    exact m (mem_breaks.mpr ⟨top,bad⟩)
  obtain ⟨x,path,hx⟩ := ex
  refine ⟨x,hx,fun old => c fun y => ?_⟩
  have keep : access p D s x v := by rw [access,ite_eq_left top]; exact ⟨hx.1,path⟩
  exact ⟨fun a => (d.single old a) ▸ keep,fun a => ((d.expose h s).single keep a) ▸ old⟩

theorem Preferred.amortized (d : Preferred p D) (h : Rooted p) (s : V)
    {b : ℕ} (size : Fintype.card V < 2^b) :
    changes D (access p D s) + potential p (access p D s) ≤ potential p D + 2*b := by
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (h.break_count s size)) _)
  have eq (S : Finset V) : S.card = ∑ v, if v ∈ S then 1 else 0 := by simp
  unfold changes potential
  rw [eq,eq (univ.filter (due p (access p D s))),eq (univ.filter (due p D)),eq (breaks p s),
    Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro v _
  simp only [mem_filter,mem_univ,true_and]
  by_cases m : v ∈ breaks p s
  · rw [ite_eq_left m]
    split_ifs <;> omega
  rw [ite_eq_right m]
  by_cases top : Above p s v
  · rw [ite_eq_right (h.after_access top m)]
    by_cases c : changed D (access p D s) v
    · rw [ite_eq_left c,ite_eq_left (d.change_due h top m c)]; omega
    · rw [ite_eq_right c]; omega
  have same : ∀ x, D x v ↔ access p D s x v := by simp [access,top]
  have no : ¬ changed D (access p D s) v := not_not.mpr same
  have eqv : due p D v ↔ due p (access p D s) v := by simp [due,access,top]
  simp only [ite_eq_right no,← eqv]
  omega

end GraphAlgorithms.DynamicForest

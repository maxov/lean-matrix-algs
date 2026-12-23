module
public import Algorithms.Foundations.Sequence.Discovery
public import Mathlib.Data.Finset.Image

/-! The discovery traversal with one report per new vertex computes the
least set closed under expansion that contains the seeds. -/
@[expose] public section
namespace RAMLib.Sequence
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] (adj : V → List V)

def discovery : Search V V V := ⟨id,adj,some⟩

def closure (fuel : ℕ) (seeds : List V) :=
  ((discovery adj).visit fuel ∅ seeds).toFinset

private theorem visit_closed (k : ℕ) (A : Finset V) (xs : List V)
    (room : (discovery adj).budget A xs ≤ k) :
    let S := A ∪ ((discovery adj).visit k A xs).toFinset
    (∀ v ∈ xs, v ∈ S) ∧ (∀ v ∈ S, v ∉ A → ∀ w ∈ adj v, w ∈ S) ∧
      ∀ p : V → Prop, (∀ v ∈ A, p v) → (∀ v ∈ xs, p v) →
        (∀ v, p v → ∀ w ∈ adj v, p w) → ∀ v ∈ S, p v := by
  induction k generalizing A xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero (by unfold Search.budget at room; omega)
    subst xs
    simp [Search.visit]; grind
  | succ k ih =>
    cases xs with
    | nil => simp [Search.visit]; grind
    | cons x xs =>
      by_cases old : x ∈ A
      · rw [Search.budget_hit] at room
        have h := ih A xs (by omega)
        rw [Search.visit]
        simp only [show (discovery adj).target x = x from rfl, ite_eq_left old]
        exact ⟨fun v hv => (List.mem_cons.mp hv).elim
          (fun e => mem_union_left _ (e.symm ▸ old)) (h.1 v), h.2.1,
          fun p a b => h.2.2 p a (fun v m => b v (.tail _ m))⟩
      · rw [Search.budget_new (discovery adj) (x := x) old] at room
        have h := ih (insert x A) (adj x ++ xs) (Nat.le_of_succ_le_succ room)
        rw [Search.visit]
        simp only [show (discovery adj).target x = x from rfl, ite_eq_right old,
          show (discovery adj).expand = adj from rfl, show (discovery adj).report x = some x from rfl,
          Search.push,Option.toList_some,List.cons_append,List.nil_append,List.toFinset_cons]
        rw [union_insert,← insert_union]
        refine ⟨?_,?_,?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl|m
          · exact mem_union_left _ (mem_insert_self ..)
          exact h.1 v (List.mem_append_right _ m)
        · intro v hv fresh w hw
          by_cases eq : v = x
          · subst v; exact h.1 w (List.mem_append_left _ hw)
          exact h.2.1 v hv (by simp [eq,fresh]) w hw
        intro p a b step
        have px := b x (.head _)
        apply h.2.2 p _ _ step
        · intro v hv
          rcases mem_insert.mp hv with rfl|m
          · exact px
          exact a v m
        intro v hv
        exact (List.mem_append.mp hv).elim (step x px v) (fun m => b v (.tail _ m))

theorem closure_spec {k : ℕ} {xs : List V} (room : (discovery adj).budget ∅ xs ≤ k) :
    let S := closure adj k xs
    (∀ v ∈ xs, v ∈ S) ∧ (∀ v ∈ S, ∀ w ∈ adj v, w ∈ S) ∧
      ∀ p : V → Prop, (∀ v ∈ xs, p v) →
        (∀ v, p v → ∀ w ∈ adj v, p w) → ∀ v ∈ S, p v := by
  simpa [closure] using visit_closed adj k ∅ xs room

end RAMLib.Sequence

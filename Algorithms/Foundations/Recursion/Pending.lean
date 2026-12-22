module
public import Algorithms.Foundations.Recursion.Worklist
public import Mathlib.Data.Set.Function

/-! Transport invariants to intermediate stacks. For predicates on
individual frames it suffices to check the children of each frame. -/
@[expose] public section
namespace RAMLib.Worklist
variable {α β : Type*} (w : Worklist α β) {x : α}

theorem stackInvariant (P : List α → Prop) (init : P [x])
    (step : ∀ s : State α β, P s.1 → P (w.loop.next s).1) (i : ℕ) :
    P (w.loop.next^[i] (start x)).1 := by
  have h : Set.MapsTo w.loop.next {s | P s.1} {s | P s.1} := fun s => step s
  exact h.iterate i (x := start x) init

theorem pending (P : α → Prop) (init : P x)
    (child : ∀ a, P a → ∀ y ∈ (w.expand a).1, P y)
    (i : ℕ) : ∀ y ∈ (w.loop.next^[i] (start x)).1, P y := by
  apply w.stackInvariant (fun xs => ∀ y ∈ xs, P y) (by simpa using init)
  rintro ⟨_|⟨a,as⟩,ys⟩ ok
  · exact ok
  intro y hy
  rcases List.mem_append.mp hy with mem|mem
  · exact child a (ok _ (List.mem_cons_self ..)) y mem
  exact ok y (.tail _ mem)

end RAMLib.Worklist

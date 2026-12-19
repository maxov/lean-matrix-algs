import RealRAM.Complexity

namespace RealRAM

/-- Bounded search for composition trees with known leaf certificates.
Local hypotheses supply the leaves.
Layouts, loop invariants and budgets outside this fragment stay explicit. -/
macro "ram_time" : tactic =>
  `(tactic| solve_by_elim (config := { maxDepth := 8 })
    [ComputableWithin.comp, ComputableWithin.fixed,
      Hoare.seq, Hoare.skip])

example {α β γ : Type} {A : Layout α} {B : Layout β} {C : Layout γ}
    {f : α → β} {g : β → γ} {T : α → ℕ} {U : β → ℕ}
    (hf : ComputableWithin A B (GraphOf f) T) (hg : ComputableWithin B C (GraphOf g) U) :
    ComputableWithin A C (GraphOf (g ∘ f)) (fun x => T x + U (f x)) := by
  ram_time

example {p q r : Extended 0} {P Q R S : Assertion} {a b c : ℕ}
    (hp : Hoare p P Q a) (hq : Hoare q Q R b) (hr : Hoare r R S c) :
    Hoare (p ;; q ;; r) P S (a + (b + c)) := by
  ram_time

end RealRAM

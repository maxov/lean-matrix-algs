import RealRAM.Complexity

namespace RealRAM

/-- Bounded search for composition trees with known leaf certificates.
Local hypotheses supply the leaves.
Layouts, loop invariants and budgets outside this fragment stay explicit. -/
macro "ram_time" : tactic =>
  `(tactic| solve_by_elim (config := { maxDepth := 8 })
    [ComputableInTime.comp, ComputableInTime.fixed, Computes.comp,
      Triple.seq, Triple.skip])

example {α β γ : Type} {A : Rep α} {B : Rep β} {C : Rep γ}
    {f : α → β} {g : β → γ} {T : α → ℕ} {U : β → ℕ}
    (hf : ComputableInTime A B f T) (hg : ComputableInTime B C g U) :
    ComputableInTime A C (g ∘ f) (fun x => T x + U (f x)) := by
  ram_time

example {p q r : Cmd} {P Q R S : Assertion} {a b c : ℕ}
    (hp : Triple p P Q a) (hq : Triple q Q R b) (hr : Triple r R S c) :
    Triple (p ;; q ;; r) P S (a + (b + c)) := by
  ram_time

end RealRAM

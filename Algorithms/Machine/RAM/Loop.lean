module

public import Algorithms.Machine.RAM.Realization
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Function.Iterate

/-! Loop rules on Frontier executions. A potential pays for each taken test, the
body (including any counter update), and the back edge. The last test costs two. -/

public section

namespace RAMLib.Realizes
open Cslib.GenericRAM

variable {M : Model} {r : ℕ} {α : Type*} {body : Code M r} {c : Cond M r}
    {F : Data M r → Data M r → Prop}

/-- An early-exit loop. The ordinary function `finish` is unchanged by each
iteration and agrees with the state at exit. The potential need only pay the
actual input-dependent cost on states where the guard holds. -/
theorem loop {A : Rep M r α} {next : α → α} {cost : α → ℕ}
    (run : α → Bool) (finish : α → α) (potential : α → ℕ)
    (guard : ∀ k a s, A k a s → c.eval k s = some (run a))
    (step : Realizes body (fun k a s => A k a s ∧ run a = true) A next cost F)
    (pay : ∀ a, run a = true → cost a + 2 + potential (next a) ≤ potential a)
    (progress : ∀ a, run a = true → finish (next a) = finish a)
    (done : ∀ a, run a = false → finish a = a)
    (refl : ∀ s, F s s) (trans : ∀ s t u, F s t → F t u → F s u) :
    Realizes (.loop c body) A A finish (fun a => potential a + 2) F := by
  intro k a s hs
  let P (b : α) (t : Data M r) := A k b t ∧ finish b = finish a ∧ F s t
  obtain ⟨b, t, exec, ⟨ht, eq, hf⟩, stop⟩ :=
    Cslib.Program.ExecWithin.loop_potential_state
      (I := instructionSet (M := M) k r) (t := c) (body := body) P potential
      (by
        rintro b t ⟨ht, eq, hf⟩ test
        have yes := Option.some.inj ((guard k b t ht).symm.trans test)
        obtain ⟨u, exec, hu, htu⟩ := step k b t ⟨ht, yes⟩
        exact ⟨_, u, _, exec, ⟨hu, (progress b yes).trans eq, trans s t u hf htu⟩, pay b yes⟩)
      (show P a s from ⟨hs, rfl, refl s⟩)
      (by
        intro b t h no
        change ¬c.eval k t = some true at no
        change c.eval k t = some false
        simpa [guard k b t h.1] using no)
  have exit := done b (Option.some.inj ((guard k b t ht).symm.trans stop))
  exact ⟨t, exec, by rw [← eq, exit]; exact ht, hf⟩

/-- A left fold with a counted guard. Both the result and the per-iteration
cost refer to the same prefix of the mathematical computation. -/
theorem foldRange {m : ℕ} (A : ℕ → Rep M r α) (f : α → ℕ → α) (cost : ℕ → α → ℕ)
    (guard : ∀ i k a s, i ≤ m → A i k a s → c.eval k s = some (decide (i < m)))
    (step : ∀ i, i < m → Realizes body (A i) (A (i+1)) (fun a => f a i) (cost i) F)
    (refl : ∀ s, F s s) (trans : ∀ s t u, F s t → F t u → F s u) :
    Realizes (.loop c body) (A 0) (A m) (fun a => (List.range m).foldl f a)
      (fun a => (∑ i ∈ Finset.range m, (cost i ((List.range i).foldl f a) + 2)) + 2) F := by
  intro k a s hs
  let val (i : ℕ) := (List.range i).foldl f a
  let bill (j : ℕ) := ∑ i ∈ Finset.range j, (cost i (val i) + 2)
  have add (i : ℕ) : bill (i+1) = bill i + (cost i (val i) + 2) :=
    Finset.sum_range_succ _ _
  have mono : Monotone bill := monotone_nat_of_le_succ fun i => by rw [add]; omega
  let P (i : ℕ) (t : Data M r) := i ≤ m ∧ A i k (val i) t ∧ F s t
  obtain ⟨i, t, exec, h, stop⟩ :=
    Cslib.Program.ExecWithin.loop_potential_state
      (I := instructionSet (M := M) k r) (t := c) (body := body) P (fun i => bill m - bill i)
      (by
        rintro i t ⟨le, ht, hf⟩ test
        change c.eval k t = some true at test
        have hi : i < m := by simpa [guard i k _ t le ht] using test
        obtain ⟨u, run, hu, frame⟩ := step i hi k _ t ht
        refine ⟨i+1, u, _, run, ⟨hi, ?_, trans s t u hf frame⟩, ?_⟩
        · simpa [val, List.range_succ, List.foldl_append] using hu
        · have := mono (show i+1 ≤ m from hi)
          rw [add i] at this ⊢
          omega)
      (show P 0 s from ⟨Nat.zero_le _, hs, refl s⟩)
      (by
        intro i t h no
        change ¬c.eval k t = some true at no
        change c.eval k t = some false
        simpa [guard i k _ t h.1 h.2.1] using no)
  change c.eval k t = some false at stop
  have ge : m ≤ i := by simpa [guard i k _ t h.1 h.2.1] using stop
  obtain rfl := h.1.antisymm ge
  exact ⟨t, exec.mono (Nat.add_le_add_right (Nat.sub_le _ _) 2), h.2⟩

end RAMLib.Realizes

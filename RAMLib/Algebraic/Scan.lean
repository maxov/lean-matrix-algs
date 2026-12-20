module

public import CslibFrontier.Computability.GenericRAM.Algebraic.Structured

/-!
# Counted scans on the algebraic RAM

The loop guard compares two word registers. An invariant identifies the index and bound
at every iteration. The body must advance the index and pays for that increment.
-/

@[expose] public section

namespace RAMLib.Algebraic

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r : ℕ}

/-- Continue while the index is strictly below the length. -/
def belowLength (idx len : Fin r) : Cond (model K less) r := .test .wordLt ![idx, len]

/-- Scan indices `0, …, m-1`. Frontier charges the two loop instructions per iteration
and two instructions to leave, including when the length is zero. -/
theorem scan {w m b : ℕ} {body : Code (model K less) r} {s : Data (model K less) r}
    (idx len : Fin r) (fit : m < 2 ^ w)
    (I : ℕ → Data (model K less) r → Prop)
    (header : ∀ i d, I i d → d.regs idx = .inl i ∧ d.regs len = .inl m)
    (start : I 0 s)
    (step : ∀ i d, I i d → i < m → ∃ e, ExecWithin w body d e b ∧ I (i + 1) e) :
    ∃ t, ExecWithin w (.loop (belowLength idx len) body) s t (m * (b + 2) + 2) ∧ I m t := by
  let P (i : ℕ) (d : Data (model K less) r) := i ≤ m ∧ I i d
  have guard (i d) (h : P i d) :
      (belowLength (K := K) (less := less) idx len).eval w d = some (decide (i < m)) := by
    obtain ⟨hi, hm⟩ := header i d h.2
    simp [belowLength, Cond.eval, admissible, evalTest, Fin.forall_fin_two,
      hi, hm, h.1.trans_lt fit, fit]
  obtain ⟨j, t, run, h, stop⟩ :=
    Cslib.Program.ExecWithin.loop_invariant_state
      (I := instructionSet (M := model K less) w r)
      (t := belowLength idx len) (body := body) (T := b) P (fun i => m - i)
      (by
        intro i d hd test
        change (belowLength idx len).eval w d = some true at test
        have hi : i < m := by simpa [guard i d hd] using test
        obtain ⟨e, he, inv⟩ := step i d hd.2 hi
        exact ⟨i + 1, e, he, ⟨hi, inv⟩, by omega⟩)
      (show P 0 s from ⟨Nat.zero_le _, start⟩)
      (by
        intro i d hd test
        change ¬(belowLength idx len).eval w d = some true at test
        change (belowLength idx len).eval w d = some false
        simpa [guard i d hd] using test)
  change (belowLength idx len).eval w t = some false at stop
  have hj : m ≤ j := by simpa [guard j t h] using stop
  have eq := h.1.antisymm hj
  subst j
  exact ⟨t, run, h.2⟩

end RAMLib.Algebraic

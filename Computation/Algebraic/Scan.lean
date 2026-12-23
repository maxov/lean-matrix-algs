module

public import Computation.RAM.Access
public import CslibFrontier.Computability.GenericRAM.Algebraic.Structured
public import Computation.RAM.Loop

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

theorem wordLt_eval {w i m : ℕ} {idx len : Fin r} {s : Data (model K less) r}
    (fi : i < 2^w) (fm : m < 2^w) (hi : s.regs idx = .inl i) (hm : s.regs len = .inl m) :
    (belowLength idx len).eval w s = some (decide (i < m)) := by
  simp [belowLength, Cond.eval, admissible, evalTest, Fin.forall_fin_two, hi, hm, fi, fm]

/-- Descend by any strictly decreasing measure, for example the depth of a
heap cursor. The last test, jumps and back edges are all charged. -/
theorem descend {w lo j b : ℕ} {body : Code (model K less) r} {s : Data (model K less) r}
    (base idx : Fin r) (fit : lo < 2^w) (μ : ℕ → ℕ)
    (I : ℕ → Data (model K less) r → Prop)
    (header : ∀ i d, I i d → d.regs base = .inl lo ∧ d.regs idx = .inl i ∧ i < 2^w)
    (start : I j s)
    (step : ∀ i d, I i d → lo < i → ∃ k e, ExecWithin w body d e b ∧ I k e ∧ μ k < μ i) :
    ∃ k t, ExecWithin w (.loop (belowLength base idx) body) s t (μ j * (b+2)+2) ∧
      I k t ∧ k ≤ lo := by
  have guard (i d) (h : I i d) :
      (belowLength (K := K) (less := less) base idx).eval w d = some (decide (lo < i)) :=
    wordLt_eval fit (header i d h).2.2 (header i d h).1 (header i d h).2.1
  obtain ⟨k,t,run,h,exit⟩ := Cslib.Program.ExecWithin.loop_invariant_state
    (I := instructionSet (M := model K less) w r) (t := belowLength base idx)
    (body := body) (T := b) I μ
    (by
      intro i d hd test
      change (belowLength base idx).eval w d = some true at test
      exact step i d hd (by simpa [guard i d hd] using test))
    start (by
      intro i d hd test
      change ¬(belowLength base idx).eval w d = some true at test
      change (belowLength base idx).eval w d = some false
      simpa [guard i d hd] using test)
  change (belowLength base idx).eval w t = some false at exit
  exact ⟨k,t,run,h,by simpa [guard k t h] using exit⟩

/-- A checked header suffices for a fault-free guard, including at the exit. -/
theorem belowLength_eval {w i m : ℕ} {idx len : Fin r} {s : Data (model K less) r}
    (fit : m < 2 ^ w) (le : i ≤ m) (hi : s.regs idx = .inl i) (hm : s.regs len = .inl m) :
    (belowLength idx len).eval w s = some (decide (i < m)) :=
  wordLt_eval (le.trans_lt fit) fit hi hm

/-- Count successful tests in the proof even when the machine stores
the loop position implicitly, for instance as a field power. -/
theorem iterateExact {w lo m b : ℕ} {body : Code (model K less) r} {s : Data (model K less) r}
    (test : Cond (model K less) r) (le : lo ≤ m)
    (I : ℕ → Data (model K less) r → Prop)
    (guard : ∀ i d, I i d → i ≤ m → test.eval w d = some (decide (i < m)))
    (start : I lo s)
    (step : ∀ i d, I i d → i < m → ∃ e, Exec w body d e b ∧ I (i + 1) e) :
    ∃ t, Exec w (.loop test body) s t ((m-lo) * (b + 2) + 2) ∧ I m t := by
  suffices ∀ i j, i+j = m → ∀ d, I i d →
      ∃ t, Exec w (.loop test body) d t (j*(b+2)+2) ∧ I m t from
    this lo (m-lo) (Nat.add_sub_of_le le) s start
  intro i j
  induction j generalizing i with
  | zero =>
    intro he d hd
    rw [Nat.add_zero] at he
    subst i
    rw [zero_mul,zero_add]
    exact ⟨d,.loop_exit ((guard m d hd le_rfl).trans (by simp)),hd⟩
  | succ j ih =>
    intro he d hd
    have lt : i < m := by omega
    obtain ⟨e,run,next⟩ := step i d hd lt
    obtain ⟨t,loop,done⟩ := ih (i+1) (by omega) e next
    rw [show (j+1)*(b+2)+2 = b+(j*(b+2)+2)+2 by rw [Nat.succ_mul]; omega]
    exact ⟨t,.loop_iter ((guard i d hd lt.le).trans (by simp [lt])) run loop,done⟩

/-- Exact cost for a fixed-cost scan, e.g. a straight-line element update.
The two extra exit instructions are charged even when the range is empty. -/
theorem scanFromExact {w lo m b : ℕ} {body : Code (model K less) r} {s : Data (model K less) r}
    (idx len : Fin r) (fit : m < 2 ^ w) (le : lo ≤ m)
    (I : ℕ → Data (model K less) r → Prop)
    (header : ∀ i d, I i d → d.regs idx = .inl i ∧ d.regs len = .inl m)
    (start : I lo s)
    (step : ∀ i d, I i d → i < m → ∃ e, Exec w body d e b ∧ I (i + 1) e) :
    ∃ t, Exec w (.loop (belowLength idx len) body) s t ((m-lo) * (b + 2) + 2) ∧ I m t := by
  exact iterateExact _ le I (fun i d inv h =>
    belowLength_eval fit h (header i d inv).1 (header i d inv).2) start step

theorem scanExact {w m b : ℕ} {body : Code (model K less) r} {s : Data (model K less) r}
    (idx len : Fin r) (fit : m < 2 ^ w)
    (I : ℕ → Data (model K less) r → Prop)
    (header : ∀ i d, I i d → d.regs idx = .inl i ∧ d.regs len = .inl m)
    (start : I 0 s)
    (step : ∀ i d, I i d → i < m → ∃ e, Exec w body d e b ∧ I (i + 1) e) :
    ∃ t, Exec w (.loop (belowLength idx len) body) s t (m * (b + 2) + 2) ∧ I m t :=
  scanFromExact idx len fit (Nat.zero_le _) I header start step

/-- Scan indices `lo, …, m-1`. Frontier charges the two loop instructions per iteration
and two instructions to leave, including when the length is zero. -/
theorem scanFrom {w lo m b : ℕ} {body : Code (model K less) r} {s : Data (model K less) r}
    (idx len : Fin r) (fit : m < 2 ^ w) (le : lo ≤ m)
    (I : ℕ → Data (model K less) r → Prop)
    (header : ∀ i d, I i d → d.regs idx = .inl i ∧ d.regs len = .inl m)
    (start : I lo s)
    (step : ∀ i d, I i d → i < m → ∃ e, ExecWithin w body d e b ∧ I (i + 1) e) :
    ∃ t, ExecWithin w (.loop (belowLength idx len) body) s t ((m - lo) * (b + 2) + 2) ∧ I m t := by
  let P (i : ℕ) (d : Data (model K less) r) := i ≤ m ∧ I i d
  have guard (i d) (h : P i d) :
      (belowLength (K := K) (less := less) idx len).eval w d = some (decide (i < m)) := by
    obtain ⟨hi, hm⟩ := header i d h.2
    exact belowLength_eval fit h.1 hi hm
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
      (show P lo s from ⟨le, start⟩)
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

/-- Scan indices `0, …, m-1`. Frontier charges the two loop instructions per iteration
and two instructions to leave, including when the length is zero. -/
theorem scan {w m b : ℕ} {body : Code (model K less) r} {s : Data (model K less) r}
    (idx len : Fin r) (fit : m < 2 ^ w)
    (I : ℕ → Data (model K less) r → Prop)
    (header : ∀ i d, I i d → d.regs idx = .inl i ∧ d.regs len = .inl m)
    (start : I 0 s)
    (step : ∀ i d, I i d → i < m → ∃ e, ExecWithin w body d e b ∧ I (i + 1) e) :
    ∃ t, ExecWithin w (.loop (belowLength idx len) body) s t (m * (b + 2) + 2) ∧ I m t :=
  scanFrom idx len fit (Nat.zero_le _) I header start step

theorem writesScan {w m b : ℕ} {body : Code (model K less) r} {s : Data (model K less) r}
    {W : Set ℕ} (idx len : Fin r) (fit : m < 2^w)
    (I : ℕ → Data (model K less) r → Prop)
    (header : ∀ i d, I i d → d.regs idx = .inl i ∧ d.regs len = .inl m)
    (start : I 0 s)
    (step : ∀ i d, I i d → i < m →
      ∃ e, ExecWithin w body d e b ∧ WritesIn w body d W ∧ I (i + 1) e) :
    WritesIn w (.loop (belowLength idx len) body) s W := by
  apply AtOps.loop (fun i d => i ≤ m ∧ I i d) (a := 0) ⟨Nat.zero_le _,start⟩
  rintro i d ⟨le,h⟩ test
  obtain ⟨hi,hm⟩ := header i d h
  have lt : i < m := by simpa [belowLength_eval fit le hi hm] using test
  obtain ⟨e,run,safe,next⟩ := step i d h lt
  exact ⟨safe,i+1,e,b,run,lt,next⟩

theorem scanWithWrites {w m b : ℕ} {body : Code (model K less) r} {s : Data (model K less) r}
    {W : Set ℕ} (idx len : Fin r) (fit : m < 2^w)
    (I : ℕ → Data (model K less) r → Prop)
    (header : ∀ i d, I i d → d.regs idx = .inl i ∧ d.regs len = .inl m)
    (start : I 0 s)
    (step : ∀ i d, I i d → i < m →
      ∃ e, ExecWithin w body d e b ∧ WritesIn w body d W ∧ I (i + 1) e) :
    ∃ t, ExecWithin w (.loop (belowLength idx len) body) s t (m*(b+2)+2) ∧
      WritesIn w (.loop (belowLength idx len) body) s W ∧ I m t := by
  obtain ⟨t,run,h⟩ := scan (b := b) (body := body) idx len fit I header start
    (fun i d hd hi => let ⟨e,r,_,inv⟩ := step i d hd hi; ⟨e,r,inv⟩)
  exact ⟨t,run,writesScan idx len fit I header start step,h⟩

end RAMLib.Algebraic

namespace RAMLib.Realizes

open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

/-- Iterate a verified implementation. The indexed representation exposes the loop counter
but leaves the mathematical step independent of that counter. The body pays for advancing
the counter. The effect relation must hold initially and compose across iterations. -/
theorem iterate {K α : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r m b : ℕ} {body : Code (model K less) r} {f : α → α}
    {F : Data (model K less) r → Data (model K less) r → Prop}
    (idx len : Fin r) (A : ℕ → Rep (model K less) r α)
    (header : ∀ i w x d, A i w x d →
      m < 2 ^ w ∧ d.regs idx = .inl i ∧ d.regs len = .inl m)
    (step : ∀ i, i < m → Realizes body (A i) (A (i+1)) f (fun _ => b) F)
    (refl : ∀ s, F s s) (trans : ∀ s t u, F s t → F t u → F s u) :
    Realizes (.loop (belowLength idx len) body) (A 0) (A m) (f^[m])
      (fun _ => m * (b + 2) + 2) F := by
  have folded := foldRange (body := body) (c := belowLength idx len) (m := m)
    A (fun a _ => f a) (fun _ _ => b)
    (fun i w a s le h => by
      obtain ⟨fit, hi, hm⟩ := header i w a s h
      exact belowLength_eval fit le hi hm)
    step refl trans
  simpa [List.foldl_const] using folded

end RAMLib.Realizes
